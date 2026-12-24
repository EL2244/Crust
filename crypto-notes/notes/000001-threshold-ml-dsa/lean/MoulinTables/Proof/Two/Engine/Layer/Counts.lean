import MoulinTables.Proof.Two.Engine.Layer.Defs
import MoulinTables.Proof.Engine.Opened.StepCounts

/-! # The calls of the common program, of the game on keys and of the translator, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Keying
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
open MoulinTables.Run.Local (leaves_map leaves_map' leaves_seq leaves_ite)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {ν : Shares → PMF Pair}
variable {α β τ : Type}

section General
variable {Q Q' σ γ : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ}
theorem free_each {n : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, (f i).Spent w 0) : (each n f).Spent w 0 := Spend.mono (Spend.each hf) (by simp)
theorem free_serve {w' : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Spent w' 0) (x : Prog Q R α) (s : σ) :
    (x.serve h s).Spent w' 0 := Spend.serve (w := fun _ => 0) hh (Spend.none _ (fun _ => rfl) 0) s
theorem leaves_serve {P : α → Prop} {x : Prog Q R α} (hx : Leaves P x) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (x.serve h s) := by
  induction x generalizing s with
  | ret a => exact hx
  | draw l k ih => exact fun b => ih b (hx b) s
  | ask c k ih => exact leaves_seq _ fun r => ih r.1 (hx r.1) r.2
/-- A step may take from the stock after its first part. -/
theorem stock_falls {x : Prog Q R γ} {c m φ : ℕ} {Φ : α → ℕ} (hx : x.Spent w c) {J : γ → Prop} (hJ : Leaves J x) {y : γ → Prog Q R α}
    (hy : ∀ g, J g → ∃ d, d ≤ φ ∧ (y g).Spent w d ∧ Leaves (Φ · ≤ φ - d) (y g)) {f : α → Prog Q R β} (hf : ∀ r, (f r).Spent w (m + Φ r)) :
    ((x >>= y) >>= f).Spent w (c + m + φ) := by
  induction x generalizing c with
  | ret g =>
    obtain ⟨d, le, s, l⟩ := hy g hJ
    exact Spend.mono (stock_stays s l hf) (by omega)
  | draw l k ih => exact fun b => ih b (hx b) (hJ b)
  | ask z k ih => exact ⟨hx.1.trans (by omega), fun r => Spend.mono (ih r (hx.2 r) (hJ r)) (by have := hx.1; omega)⟩
variable {ask : (z : L.Ask) → Prog Q R z.Ans} (h : ∀ z, (ask z).Spent w 0)
include h
theorem free_pads (k j l) : (L.pads ask k j l).Spent w 0 := free_each fun i => by
  cases k i; exacts [trivial, Spend.map (h _)]
theorem free_parts (k j a) : (L.parts ask k j a).Spent w 0 := by
  have b (κ : Option L.Secret) (g l) : (Option.elim κ (pure 0) fun κ => do
      let x : F.R.K ← ask (.part κ a g l false); let y : F.R.K ← ask (.part κ a g l true); pure fun b => if b then y else x : Prog Q R (Bool → F.R.K)).Spent w 0 := by
    cases κ; exacts [trivial, Spend.zero (h _) fun _ => Spend.zero (h _) fun _ => trivial]
  exact Spend.zero (free_each fun _ => b ..) fun _ => Spend.zero (free_each fun _ => b ..) fun _ => trivial
end General
/-- The parties that have not read their keys. -/
def unread (k : L.Rings) : ℕ := #{j | k j = none}
theorem unread_update {k : L.Rings} {j} (e : k j = none) (r) : unread (update k j (some r)) + 1 = unread k := by
  have : ({l | update k j (some r) l = none} : Finset p.Party) = ({l | k l = none} : Finset p.Party).erase j := by
    ext l; by_cases d : l = j <;> simp [d]
  rw [unread, this, unread, card_erase_add_one (by simpa using e)]
theorem unread_first : unread (L := L) (fun _ => none) = p.N := by simp [unread]
theorem falls {k : L.Rings} {j} (e : k j = none) (r) (n : ℕ) : n ≤ n * unread k ∧ n * unread (update k j (some r)) ≤ n * unread k - n := by
  rw [← unread_update e r, Nat.mul_add]; omega

/-! ## Honest code -/
section Code
variable {Q : Type} {A : Q → Type} {w : (Q ⊕ Bytes) ⊕ Wire.Table F.R → ℕ} (hH : ∀ z, w (.inl (.inr z)) = 0) (hT : ∀ z, w (.inr (.hash z)) = 0)
include hT in
theorem free_look (z : Wire.Hash F.R) : (look (.hash z) : F.Code Q A _).Spent w 0 := Spend.call (hT z).le
theorem free_all {ι : Type} [Fintype ι] {f : ι → F.Code Q A β} (h : ∀ i, (f i).Spent w 0) : (all f).Spent w 0 := Spend.map (free_each fun _ => h _)
include hT in
theorem free_bare (D) (m : Mine F.R) (j chals t l) : (m.bare D j chals t l : F.Code Q A _).Spent w 0 := by
  cases l
  · exact Spend.ite (Spend.map (Spend.zero (free_all fun _ => Spend.map (free_look hT _)) fun _ => Spend.zero (free_all fun _ => Spend.map (free_look hT _)) fun _ =>
      Spend.zero (free_all fun _ => Spend.map (free_look hT _)) fun _ => trivial)) trivial
  · trivial
  · exact Spend.map (free_each fun i => Spend.ite (Spend.map (free_look hT _)) trivial)
include hT in
theorem free_streams (m : Mine F.R) (j t l) : (m.streams j t l : F.Code Q A _).Spent w 0 := by
  cases l
  · exact Spend.ite (Spend.map (free_all fun y : Cell p × p.Party => free_look hT (.row _ j y.1 y.2 _))) trivial
  · trivial
  · exact Spend.map (free_each fun i => Spend.ite (free_look hT _) trivial)
include hH
theorem free_hashed (z) : (hashed z : F.Code Q A _).Spent w 0 := Spend.call (hH z).le
theorem free_beside (key) (x : Two.Code p α) (W) : (Frame.beside key x W : F.Code Q A _).Spent w 0 := by
  refine free_serve ?_ _ _
  rintro (z | z) W
  exacts [Spend.map (free_hashed hH z), Spend.ite (Spend.sample _ _) trivial]
theorem free_accepts (k m s) : (accepts hashed 55 k m s : F.Code Q A Prop).Spent w 0 := by
  have a : (accepts hashed 55 k m s : F.Code Q A Prop) = (accepts call 55 k m s).via hashed := by simp only [via_accepts', via_call]
  exact a ▸ Spend.via (w := fun _ => 0) (free_hashed hH) (Spend.none _ (fun _ => rfl) 0)
theorem free_last (key : Key) (m) (B : Book p) : (last key m B : F.Code Q A Prop).Spent w 0 := Spend.last (free_accepts hH ..) fun _ => trivial
end Code

/-- The moves that run the code of `Frame.turn`. -/
def Plain : F.Turn C C' L.Post → Prop | .commit .. | .late _ | .fix _ => False | _ => True
/-- The one call that a move hands on. -/
def handed (w : Big L → ℕ) : F.Turn C C' L.Post → ℕ
  | .draw j => w (.inl (.inl (.inl (.inl (.inr (.draw j (V.beside j))))))) | .start j x => w (.inl (.inl (.inl (.inl (.inr (.run (.start j x ())))))))
  | .engine (.inl z) => w (.inl (.inl (.inl z.call))) | .engine (.inr z) => w (.inl (.inl (.inr z))) | _ => 0
theorem spent_top {w : Big L → ℕ} (c : V.Call) {n} (h : w (.inl (.inl (.inl c))) ≤ n) :
    (port (F := F) (L.lift (call (R := Outer.Ans V.O.Ans) c))).Spent w n := by
  rw [port, Layers.lift, via_call, via_call]; exact Spend.call h
theorem spent_ask {w : Big L → ℕ} (z : L.Ask) {n} (h : w (.inl (.inl (.inr z))) ≤ n) : (L.ask z).Spent w n := by
  rw [Layers.ask, port, via_call]; exact Spend.call h
variable {N : ℕ} {key : Key} {υ : F.Dg → F.Rounds}
theorem turn_spent {w : Big L → ℕ} (hT : ∀ z, w (.inr (.hash z)) = 0) (store : ∀ k l v y, w (.inl (.inl (.inl (.inl (.inr (.run (.store k l v y))))))) = 0)
    (result : ∀ j n, w (.inl (.inl (.inl (.inl (.inr (.run (.result j n))))))) = 0) {x} (hx : Plain x) (s) :
    (Frame.turn N L.ports key υ x s).Spent w (handed w x) := by
  cases x with
  | commit | late | fix => exact hx.elim
  | hash z => exact Spend.map (free_look hT z)
  | key named ring gram =>
    simp only [Frame.turn]
    exact Spend.ite trivial (Spend.ite (Spend.zero (Spend.forM (fun _ => spent_top _ (store ..).le) _) fun _ =>
      Spend.zero (Spend.forM (fun _ => spent_top _ (store ..).le) _) fun _ => trivial) trivial)
  | read => trivial
  | draw j => exact Spend.ite trivial (Spend.map (spent_top _ le_rfl))
  | start j x => exact Spend.ite (Spend.map (spent_top _ le_rfl)) trivial
  | collect j n =>
    simp only [Frame.turn]
    cases s.runs j n
    exacts [trivial, Spend.map (spent_top _ (result ..).le)]
  | «show» => trivial
  | engine z => cases z; exacts [Spend.map (spent_top _ le_rfl), Spend.map (spent_ask _ le_rfl)]
theorem turn_keeps {x} (hx : Plain x) (s : F.Home) : Leaves (fun r => r.2.desk.committed = s.desk.committed) (Frame.turn N L.ports key υ x s) := by
  cases x with
  | commit | late | fix => exact hx.elim
  | hash z => exact leaves_map _ fun _ => rfl
  | key named ring gram =>
    simp only [Frame.turn]
    exact leaves_ite rfl (leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => rfl) rfl)
  | read => rfl
  | draw j => exact leaves_ite rfl (leaves_map _ fun g => by dsimp only; split_ifs <;> rfl)
  | start j x => exact leaves_ite (leaves_map _ fun b => by cases b <;> cases x <;> rfl) rfl
  | collect j n =>
    simp only [Frame.turn]
    cases s.runs j n
    exacts [rfl, leaves_map _ fun o => by cases o <;> rfl]
  | «show» => simp only [Frame.turn]; split_ifs <;> exact rfl
  | engine z => exact leaves_map _ fun _ => rfl
theorem turn_plain {x} (hx : Plain x) (hd : ∀ j, x ≠ .draw j) (s k) :
    L.turn N key υ x (s, k) = (fun r => (r.1, r.2, k)) <$> Frame.turn N L.ports key υ x s := by
  cases x <;> first | rfl | exact hx.elim | exact (hd _ rfl).elim

/-! ## The common program -/
/-- The weight of a call before the host has answered its part. -/
def before (w : A L ⊕ (scheme L ν).Want → ℕ) : Big L ⊕ (scheme L ν).Want → ℕ
  | .inl (.inl (.inl (.inl _))) => 0 | .inl (.inl (.inl (.inr z))) => w (.inl (.inl (.inl z))) | .inl (.inl (.inr z)) => w (.inl (.inl (.inr z)))
  | .inl (.inr z) => w (.inl (.inr z)) | .inr y => w (.inr y)
theorem code_spent {w} (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) (c t) : (codeD L ν h c t).Spent w (before w c) := by
  rcases c with (((c | z) | z) | z) | y
  · exact fun _ => trivial
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
/-- Honest code pays `a` for a pad and `b` for a draw, and nothing else. -/
structure Cheap (w : A L ⊕ (scheme L ν).Want → ℕ) (a b : ℕ) : Prop where
  hash : ∀ z, w (.inl (.inl (.inr z))) = 0
  look : ∀ z, w (.inl (.inr (.hash z))) = 0
  pad : ∀ κ l j i, ¬ Both C j i → w (.inl (.inl (.inl (.pad κ l s(j, i))))) = 0
  part : ∀ κ n g l b, ¬ Both C g l → w (.inl (.inl (.inl (.part κ n g l b)))) = 0
  pads : ∀ l c, w (.inr (.inl ⟨.inl l, c⟩)) ≤ a
  parts : ∀ n c, w (.inr (.inl ⟨.inr n, c⟩)) = 0
  draw : ∀ y, w (.inr (.inr y)) ≤ b
theorem spent_up {W : Big L ⊕ (scheme L ν).Want → ℕ} {x : F.Code L.Call L.Ans α} {n} (h : x.Spent (fun c => W (.inl c)) n) : (up x : Mid L ν α).Spent W n :=
  Spend.via (fun _ => Spend.call le_rfl) h
section Cheap
variable {w : A L ⊕ (scheme L ν).Want → ℕ} {a b : ℕ} (c : Cheap w a b)
include c
theorem padsD_spent (k j l) : (padsD L ν k j l).Spent (before w) (a * (p.N - 1)) := by
  refine Spend.mono (spent_each (a := fun i => if i = j then 0 else a) fun i => ?_) ?_
  · split_ifs with h e e
    · exact (h.2.2 e.symm).elim
    · exact Spend.call (c.pads ..)
    all_goals refine spent_up ?_; cases k i; exacts [trivial, Spend.map (spent_ask _ ((c.pad _ _ _ _ h).le.trans (Nat.zero_le _)))]
  · rw [← add_sum_erase _ _ (mem_univ j), if_pos rfl, zero_add, sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi)]
    simp [mul_comm]
theorem partsD_spent (k j n) : (partsD L ν k j n).Spent (before w) 0 := by
  have one (κ g l) : (bothD L ν κ n g l).Spent (before w) 0 := by
    unfold bothD; split_ifs with h
    · exact Spend.zero (Spend.call (c.parts ..).le) fun _ => Spend.zero (Spend.call (c.parts ..).le) fun _ => trivial
    · refine spent_up ?_; cases κ
      exacts [trivial, Spend.zero (spent_ask _ (c.part _ _ _ _ _ h).le) fun _ => Spend.zero (spent_ask _ (c.part _ _ _ _ _ h).le) fun _ => trivial]
  exact Spend.zero (free_each fun _ => one ..) fun _ => Spend.zero (free_each fun _ => one ..) fun _ => trivial
theorem sendD_spent (m k j chals t A y l) : (sendD L ν m k j chals t A y l).Spent (before w) (a * (p.N - 1)) :=
  Spend.last (padsD_spent c ..) fun _ => Spend.zero (spent_up (free_bare c.look ..)) fun _ => Spend.zero (spent_up (free_streams c.look ..)) fun _ => trivial
/-- The weight of a move. -/
def weigh (w : A L ⊕ (scheme L ν).Want → ℕ) (a b : ℕ) : Move L → ℕ
  | .inr ⟨.commit .., _⟩ => b + a * (p.N - 1) | .inr ⟨.late _, _⟩ => a * (p.N - 1) | .inr ⟨.engine (.inr z), _⟩ => w (.inl (.inl (.inl z))) | _ => 0
theorem hostD_spent (x s) : (hostD L ν N key x s).Spent (before w) (weigh w a b x) := by
  obtain ⟨s, k⟩ := s
  have plain {x} (hx : Plain x) := turn_spent (N := N) (key := key) (υ := 0) (w := fun z => before w (.inl z)) c.look (fun _ _ _ _ => rfl) (fun _ _ => rfl) hx s
  rcases x with z | ⟨z | _ | _ | _ | j | _ | _ | ⟨j, n⟩ | _ | x | z, hx⟩
  · exact spent_up (Spend.map (free_hashed c.hash z))
  case inr.fix | inr.read => exact hx.elim
  case inr.draw =>
    exact spent_up (Spend.zero (plain trivial) fun _ => Spend.ite (Spend.zero (free_each fun _ => spent_top _ le_rfl) fun _ => trivial) trivial)
  case inr.commit =>
    exact Spend.ite (Spend.bind (Spend.call (c.draw _)) (fun _ => Spend.zero (partsD_spent c ..) fun _ => Spend.map (sendD_spent c ..)) le_rfl) trivial
  case inr.late =>
    refine Spend.ite (Spend.zero (spent_up (free_beside c.hash ..)) fun r => ?_) trivial
    split
    exacts [Spend.zero (spent_up (free_beside c.hash ..)) fun _ => Spend.map (sendD_spent c ..), trivial]
  case inr.engine => cases z <;> exact spent_up (Spend.map (plain trivial))
  all_goals exact spent_up (Spend.map (plain trivial))
theorem progD_spent (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) (μ) {P : KeyShown → L.Player (Bytes × Sig)} {m} (hP : ∀ y, (P y).Spent (weigh w a b) m) :
    (progD L ν N h μ P).Spent w m := fun t => by
  have b : (bodyD L ν N P).Spent (before w) m := fun key y => by
    show Prog.Spent _ ((P y).serve (hostD L ν N key) ({ fixed := True }, fun _ => none) >>= fun r => up (last key r.1 r.2.1.desk.book)) _
    exact Spend.last (Spend.serve (hostD_spent c) (hP y) _) fun _ => spent_up (free_last c.hash ..)
  exact Spend.map (Spend.serve (code_spent h) b t)
end Cheap

theorem cheap_tables : Cheap (L := L) (ν := ν) (fun c => ((scheme L ν).onTable c).toNat) 0 0 := by
  have no {z : A L} (h : ∀ t, (scheme L ν).table t ≠ z) : ((scheme L ν).onTable (.inl z)).toNat = 0 := by simpa [Scheme.onTable] using h
  refine ⟨fun _ => no ?_, fun _ => no ?_, fun _ _ _ _ _ => no ?_, fun _ _ _ _ _ _ => no ?_, fun _ _ => le_rfl, fun _ _ => rfl, fun _ => le_rfl⟩
  all_goals rintro (t | t) e <;> cases e
theorem cheap_cells : Cheap (L := L) (ν := ν) (fun c => ((scheme L ν).onCell c).toNat) 0 0 := by
  have no {z : A L} (h : ∀ k l, (scheme L ν).cell k l ≠ z) (h' : ∀ x j, (scheme L ν).seed x j ≠ z) (h'' : ∀ s, (scheme L ν).stream s ≠ z) :
      ((scheme L ν).onCell (.inl z)).toNat = 0 := by
    simp only [Scheme.onCell, Bool.toNat_eq_zero, decide_eq_false_iff_not]
    rintro (⟨⟨k, l⟩, e⟩ | ⟨⟨x, j⟩, e⟩ | ⟨s, e⟩)
    exacts [h k l e, h' x j e, h'' s e]
  refine ⟨fun _ => no ?_ ?_ ?_, fun _ => no ?_ ?_ ?_, fun κ l j i n => no ?_ ?_ ?_, fun κ _ g l b n => no ?_ ?_ ?_, fun _ _ => le_rfl, fun _ _ => rfl, fun _ => le_rfl⟩
  case refine_7 =>
    rintro k ⟨l' | a, ⟨c, hc⟩⟩ e <;> cases e
    exact n ⟨hc.1 _ (Sym2.mem_mk_left ..), hc.1 _ (Sym2.mem_mk_right ..), fun d => hc.2 (Sym2.mk_isDiag_iff.2 d)⟩
  case refine_10 =>
    rintro k ⟨l' | a, ⟨c, hc⟩⟩ e
    · cases e
    · obtain ⟨_, _, _⟩ := c; cases e; exact n hc
  all_goals first | (intro s e; cases e; done) | (rintro k ⟨l | a, c⟩ e <;> first | cases e | exact c.elim)
theorem cheap_draws : Cheap (L := L) (ν := ν) (fun c => ((scheme L ν).draws c).toNat) 0 1 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => le_rfl, fun _ _ => rfl, fun _ => le_rfl⟩
theorem cheap_price : Cheap (L := L) (ν := ν) (scheme L ν).price 1 2 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => le_rfl, fun _ _ => rfl, fun _ => le_rfl⟩

/-! ## Each draw comes once -/
theorem leaves_up {P : α → Prop} {x : F.Code L.Call L.Ans α} (h : Leaves P x) : Leaves P (up x : Mid L ν α) := Run.Local.leaves_via h _
theorem hostD_keeps (x : Move L) (s : F.Home × L.Rings) : Leaves (fun r => s.1.desk.committed ⊆ r.2.1.desk.committed) (hostD L ν N key x s) := by
  obtain ⟨s, k⟩ := s
  rcases x with z | ⟨x, hx⟩
  · exact leaves_up (leaves_map _ fun _ => subset_rfl)
  by_cases pl : Plain x ∧ ∀ j, x ≠ .draw j
  · have e : stepD L ν N key x (s, k) = up (L.turn N key 0 x (s, k)) := by cases x <;> first | rfl | exact pl.1.elim
    show Leaves _ (stepD L ν N key x (s, k))
    rw [e, turn_plain pl.1 pl.2]
    exact leaves_up (leaves_map' (turn_keeps pl.1 s) fun _ e => e.ge)
  cases x
  case fix | read => exact hx.elim
  case draw j => exact leaves_up (Run.Local.leaves_bind (turn_keeps (x := .draw j) trivial s) fun _ e => leaves_ite (leaves_seq _ fun _ => by exact e.ge) (by exact e.ge))
  case commit => exact leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_map _ fun _ => Set.subset_insert _ _) subset_rfl
  case late =>
    refine leaves_ite (leaves_seq _ fun r => ?_) subset_rfl
    split
    exacts [leaves_seq _ fun _ => leaves_map _ fun _ => subset_rfl, subset_rfl]
  all_goals exact (pl ⟨trivial, nofun⟩).elim
theorem quiet_code (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) {x : Mid L ν α} (hx : x.Spent (before fun c => ((scheme L ν).draws c).toNat) 0) (t) :
    (x.serve (codeD L ν h) t).Calls (scheme L ν).draws 0 := Spend.calls (Spend.serve (code_spent h) hx t)
theorem progD_once (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) (μ) (P : KeyShown → L.Player (Bytes × Sig)) : Scheme.Once (progD L ν N h μ P) ∅ := by
  let J (u : (F.Home × L.Rings) × τ) (U : Set (Σ t, (scheme L ν).Cj t)) : Prop := ∀ a j, ⟨.inr a, j⟩ ∈ U → (j, a) ∈ u.1.1.desk.committed
  have map {γ δ : Type} {x : (scheme L ν).Code γ} {f : γ → δ} {U P'} (e : Scheme.OnceTo x U fun a => P' (f a)) : Scheme.OnceTo (f <$> x) U P' := by
    rw [map_eq_pure_bind]; exact e.bind fun _ _ d => d
  intro t
  refine Scheme.OnceTo.once (P := fun _ _ => True) (map fun key y => ?_)
  show Scheme.OnceTo (((P y).serve (hostD L ν N key) ({ fixed := True }, fun _ => none) >>= fun r => up (last key r.1 r.2.1.desk.book)).serve (codeD L ν h) t) _ _
  rw [serve_seq, serve_serve_pair, bind_map_left]
  refine Scheme.OnceTo.bind (Scheme.OnceTo.serve (J := J) ?_ _ fun _ _ e => e.elim)
    fun r U _ => .quiet (quiet_code h (spent_up (free_last cheap_draws.hash ..)) _) (Run.Local.leaves_true _)
  rintro x ⟨⟨s, k⟩, t⟩ U j
  refine map ?_
  by_cases d : ∃ i a hx, x = .inr ⟨.commit i a, hx⟩ ∧ Commits N s i a
  · obtain ⟨i, a, hx, rfl, d⟩ := d
    simp only [hostD, stepD, if_pos d]
    rw [serve_seq, want, serve_call, codeD, bind_map_left]
    refine (Scheme.OnceTo.draw fun e => d.1.2 (j _ _ e)).bind fun y U' e => ?_
    refine .quiet (quiet_code h (Spend.zero (partsD_spent cheap_draws ..) fun _ => Spend.map (Spend.mono (sendD_spent cheap_draws ..) (by simp))) _)
      (leaves_serve (P := fun r : _ × F.Home × L.Rings => ∀ a' (j' : p.Party), (⟨.inr a', j'⟩ : Σ t, (scheme L ν).Cj t) ∈ U' → (j', a') ∈ r.2.1.desk.committed)
        (leaves_seq _ fun _ => leaves_map _ fun _ a' j' m => ?_) _ _)
    rcases e ▸ m with m | m
    · cases m; exact Set.mem_insert ..
    · exact Set.mem_insert_of_mem _ (j _ _ m)
  · refine .quiet (quiet_code h ?_ _) (leaves_serve (P := fun r : _ × F.Home × L.Rings => ∀ a' (j' : p.Party), (⟨.inr a', j'⟩ : Σ t, (scheme L ν).Cj t) ∈ U → (j', a') ∈ r.2.1.desk.committed)
      (leaves_mono (hostD_keeps x (s, k)) fun _ e a' j' m => e (j _ _ m)) _ _)
    have := hostD_spent (ν := ν) (N := N) (key := key) cheap_draws x (s, k)
    rcases x with z | ⟨z | _ | _ | _ | _ | _ | _ | ⟨i, a⟩ | _ | x | z, hx⟩
    case inr.commit => simp only [hostD, stepD, if_neg fun e => d ⟨i, a, hx, rfl, e⟩]; trivial
    case inr.late => exact Spend.mono this (by simp [weigh])
    case inr.engine => cases z <;> exact this
    all_goals exact this
/-- **The counts of the common program.** -/
theorem progD_counts (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) (μ) {P : KeyShown → L.Player (Bytes × Sig)} {c : Tally} {q : ℕ} (hP : ∀ w, L.Calls (P w) c q) :
    (progD L ν N h μ P).Calls (scheme L ν).onTable 0 ∧ (progD L ν N h μ P).Calls (scheme L ν).onCell q ∧ (progD L ν N h μ P).Calls (scheme L ν).draws c.moves ∧
      (progD L ν N h μ P).Spent (scheme L ν).price ((p.N + 1) * c.moves) ∧ Scheme.Once (progD L ν N h μ P) ∅ := by
  refine ⟨Spend.calls (progD_spent cheap_tables h μ fun y => Spend.none _ ?_ _), Spend.calls (progD_spent cheap_cells h μ fun y => Spend.of_le ?_ (.of_calls (hP y).own)),
    Spend.calls (progD_spent cheap_draws h μ fun y => Spend.of_le ?_ (.of_calls (hP y).moves)),
    progD_spent cheap_price h μ fun y => Spend.of_le ?_ (Spend.times _ (hP y).moves), progD_once h μ P⟩
  all_goals rintro (z | ⟨z | _ | _ | _ | _ | _ | _ | ⟨i, a⟩ | _ | x | (z | z), hx⟩) <;> simp only [weigh]
  all_goals first | exact Bool.toNat_le _ | (have := i.pos; simp; omega) | exact le_rfl | (simp; done) | (simp; omega) | skip
  · simp only [Scheme.onTable, Bool.toNat_eq_zero, decide_eq_false_iff_not]; rintro ⟨t | t, e⟩ <;> cases e

end MoulinTables.Two.Run.Keying
