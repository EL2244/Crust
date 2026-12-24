import OutsideTables.Proof.Honest.Wire.Values
import OutsideTables.Proof.Honest.Memory

/-! # Single moves under fixed oracles -/
noncomputable section
namespace OutsideTables.Wire.Calm
open Common Common.KeyOnly Finset Function Classical
open Common.LowBits (fixed_bind fixed_pure fixed_sample fixed_map fixed_each)
open MoulinTables (Name Item Fp)
open OutsideTables.Honest (All Keeper step_key)
variable {p : Profile} {R : Rings p} (H : Bytes → Out) (g : Tables R) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)

/-- The vault as the book sees it on messages. -/
def wired : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl z, V => pure (H z, V)
  | .inr z, V => if Stays z then Vault.answer key z V else pure (blank z, V)
theorem wired_keeper : Keeper (p := p) H key (wired H key) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr], fun _ _ _ _ r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]⟩
theorem fixed_booked (gate : Prop) (x : Call p) (s : Desk R × Vault p) : fixed (oracles H g) (booked C Cs cap key gate x s) =
    (lawWith (wired H key) (Book.step C Cs cap gate x s.1.book) s.2).map fun r => (r.1.1, { s.1 with book := r.1.2 }, r.2) := by
  rw [booked, fixed_map, fixed_serve]
  refine congrArg (PMF.map _) (congrArg (lawWith · _ _) (funext fun z => funext fun V => ?_))
  rcases z with z | z
  · exact (fixed_map ..).trans (PMF.pure_map _ _)
  · simp only [wired, fixed_ite, fixed_sample]; rfl
/-- The message that a call sends. -/
def messageAt (B : Book p) (e : R.L × R.K) (x : Call p) (r : x.Reply) : Option (Message R) := (sends B e x r).map fun y => ⟨y.2, sendAt g C Cs y.1 y.2⟩
theorem fixed_sending (x : Call p) (e : R.L × R.K) (s : Desk R × Vault p) : fixed (oracles H g) (sending C Cs cap key x e s) =
    (lawWith (wired H key) (Book.step C Cs cap True x s.1.book) s.2).map fun r =>
      ((r.1.1, messageAt g C Cs r.1.2 e x r.1.1), { s.1 with book := r.1.2 }, r.2) := by
  rw [sending, fixed_bind, fixed_booked, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  simp only [comp, messageAt]
  cases sends r.1.2 e x r.1.1 with
  | none => rfl
  | some y => exact (fixed_map ..).trans (by rw [fixed_send, PMF.pure_map]; rfl)
/-- The state with another book and vault. -/
def State.put (s : State R) (B : Book p) (V : Vault p) : State R := (({ s.1.1 with book := B }, V), s.2)
abbrev State.book (s : State R) : Book p := s.1.1.book

variable {H g C C' Cs cap key} {s : State R}
theorem all_play {x : Move R} {P : x.Reply → State R → Prop} (h : ∀ r ∈ (fixed (oracles H g) (noting C C' Cs cap key x s)).support, P r.1 r.2) :
    All (host H g C C' Cs cap key) (play x) s P := All.call (x := Sum.inr x) h
theorem all_moved {x : Move R} (hx : ∀ a b ν, x ≠ .hand a b ν) {P : x.Reply → State R → Prop}
    (h : ∀ r ∈ (fixed (oracles H g) (move C C' Cs cap key x s.1)).support, P r.1 (r.2, s.2)) : All (host H g C C' Cs cap key) (play x) s P := by
  refine all_play fun r hr => ?_
  have e : noting C C' Cs cap key x s = (fun r => (r.1, r.2, s.2)) <$> move C C' Cs cap key x s.1 := by
    cases x <;> first | rfl | exact absurd rfl (hx _ _ _)
  rw [e, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact h z hz
theorem all_oracle (z : Oracle R) : All (host H g C C' Cs cap key) (play (.oracle z)) s fun r t => r = g (.oracle z) ∧ t = s :=
  all_moved (fun _ _ _ e => by cases e) fun r hr => by
    rw [move, fixed_map, fixed_look, PMF.pure_map] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, rfl⟩
variable (hk : s.book.key = some key.pub)
include hk
theorem all_call {x : Call p} (hx : Plain x) {P : x.Reply × Option (Message R) → State R → Prop}
    (h : ∀ z ∈ (lawWith (wired H key) (s.book.act C Cs cap True key.pub x) s.1.2).support, P (z.1.1, messageAt g C Cs z.1.2 0 x z.1.1) (s.put z.1.2 z.2)) :
    All (host H g C C' Cs cap key) (play (.call x)) s P :=
  all_moved (fun _ _ _ e => by cases e) fun r hr => by
    rw [move, if_pos hx, fixed_sending, step_key hk, PMF.mem_support_map_iff] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    exact h z hz
theorem all_answer {j n i e B} (h : s.book.act C Cs cap True key.pub (.answer j n i) = pure (True, B)) :
    All (host H g C C' Cs cap key) (play (.answer j n i e)) s fun r t => r = messageAt g C Cs B e (.answer j n i) True ∧ t = s.put B s.1.2 :=
  all_moved (fun _ _ _ e => by cases e) fun r hr => by
    rw [move, fixed_map, fixed_sending, step_key hk, h, lawWith_pure, PMF.pure_map, PMF.pure_map] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, rfl⟩
theorem all_take {j c z mac x B} (ho : s.book.orders 0 = some x) (hm : mac = ∑ a, if a ∈ C then 0 else g (.mac 0 a j (own z 0 x a)))
    (h : ∀ gate : Prop, gate → s.book.act C Cs cap gate key.pub (.take j 0 c z) = pure (True, B)) :
    All (host H g C C' Cs cap key) (play (.take j 0 c z mac)) s fun _ t => t = s.put B s.1.2 :=
  all_moved (fun _ _ _ e => by cases e) fun r hr => by
    simp only [move, macsHold, show s.1.1.book.orders 0 = some x from ho, Option.elim_some, fixed_bind, fixed_map, fixed_each, fixed_ite, fixed_look, fixed_pure,
      ite_pure, each_pure', PMF.pure_map, PMF.pure_bind] at hr
    erw [fixed_booked] at hr
    rw [step_key hk, h _ hm, lawWith_pure, PMF.pure_map] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; rfl
theorem all_seeds {j n e o B} (ho : s.book.lists j n = some o) (hm : (fun t => g (.oracle (.commit n (p.keeper (.coin n) t) (e t)))) = o.list.sealed)
    (h : ∀ gate : Prop, gate → s.book.act C Cs cap gate key.pub (.seeds j n e) = pure (True, B)) :
    All (host H g C C' Cs cap key) (play (.seeds j n e)) s fun _ t => t = s.put B s.1.2 :=
  all_moved (fun _ _ _ e => by cases e) fun r hr => by
    simp only [move, seedsHold, show s.1.1.book.lists j n = some o from ho, Option.elim_some, fixed_bind, fixed_map, fixed_each, fixed_look,
      each_pure', PMF.pure_map, PMF.pure_bind] at hr
    erw [fixed_booked] at hr
    rw [step_key hk, h _ hm, lawWith_pure, PMF.pure_map] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; rfl
theorem all_show {j n i b κ o B} (ho : s.book.lists j n = some o) (hm : let a := (o.list.at i).attempt
      (fun t => g (.oracle (.show a (p.keeper (.attempt a) t) b (κ t)))) = fun t => (s.book.kept j a.unpair.1).1 a.unpair.2 t b)
    (h : ∀ gate : Prop, gate → s.book.act C Cs cap gate key.pub (.show j n i b) = pure (True, B)) :
    All (host H g C C' Cs cap key) (play (.show j n i b κ)) s fun _ t => t = s.put B s.1.2 :=
  all_moved (fun _ _ _ e => by cases e) fun r hr => by
    simp only [move, tokensHold, Desk.shown, show s.1.1.book.lists j n = some o from ho, Option.map_some, Option.elim_some, fixed_bind, fixed_map, fixed_each,
      fixed_look, each_pure', PMF.pure_map, PMF.pure_bind] at hr
    erw [fixed_booked] at hr
    rw [step_key hk, h _ hm, lawWith_pure, PMF.pure_map] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; rfl

end OutsideTables.Wire.Calm
