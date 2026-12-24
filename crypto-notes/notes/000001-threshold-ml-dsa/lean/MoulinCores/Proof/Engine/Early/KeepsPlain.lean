import MoulinCores.Proof.Engine.Early.KeepsHold

/-! # Early calls for weights: the translator's roundings keep the pledges -/
noncomputable section
namespace MoulinCores.Run.Soon
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Core Common.Prog

section Asks
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop}
/-- All calls meet `ok`. -/
def Asks (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks ok (k b)
  | .ask x k => ok x ∧ ∀ r, Asks ok (k r)
namespace Asks
theorem bind {x : Prog Q R α} {f : α → Prog Q R β} (h : Asks ok x) (h' : ∀ a, Asks ok (f a)) : Asks ok (x >>= f) := by
  induction x with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {x : Prog Q R α} {f : α → β} (h : Asks ok x) : Asks ok (f <$> x) := h.bind fun _ => trivial
theorem via {g : (z : Q') → Prog Q R (R' z)} (h : ∀ z, Asks ok (g z)) (x : Prog Q' R' α) : Asks ok (x.via g) := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact (h z).bind ih
theorem each : ∀ {n : ℕ} {f : Fin n → Prog Q R α}, (∀ i, Asks ok (f i)) → Asks ok (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, h => (h 0).bind fun _ => (each fun i => h i.succ).bind fun _ => trivial
theorem forM {ι : Type} {f : ι → Prog Q R Unit} (h : ∀ i, Asks ok (f i)) : ∀ l : List ι, Asks ok (l.forM f)
  | [] => trivial
  | i :: l => (h i).bind fun _ => forM h l
theorem serve {Q₂ σ τ : Type} {R₂ : Q₂ → Type} {g : (z : Q) → Prog Q' R' (R z)} {k : (z : Q) → σ → Prog Q₂ R₂ (R z × σ)}
    {k' : (z : Q') → σ × τ → Prog Q₂ R₂ (R' z × σ × τ)} {t : τ} (e : ∀ z, ok z → ∀ s, (g z).serve k' (s, t) = (fun r => (r.1, r.2, t)) <$> k z s)
    {x : Prog Q R α} (h : Asks ok x) (s : σ) : (x.via g).serve k' (s, t) = (fun r => (r.1, r.2, t)) <$> x.serve k s := by
  induction x generalizing s with
  | ret a => rfl
  | draw l f ih => simp only [draw_eq, via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, fun b => ih b (h b)]
  | ask z f ih => simp only [ask_eq, via_bind, via_call, serve_seq, serve_call, e z h.1, bind_map_left, _root_.map_bind, fun b => ih b (h.2 b)]
end Asks
end Asks

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {α : Type}
variable {c : F.Copy C C'} {W : Desk F.rings} {Y : Name → Option (Pledge p)}
/-- The call is no call for weights, and a rounding keeps the pledge. -/
def Plain (Y : Name → Option (Pledge p)) : (Bytes ⊕ Wire.Move F.rings) ⊕ (F.setting C C').Hash → Prop
  | .inl (.inr (.hash (.weights ..))) => False
  | .inl (.inr (.call (.act n (.round i J υ v)) ..)) => ∀ y, Y (n, i) = some y → y = (J, υ, v)
  | _ => True
/-- Each pledge holds the values of a fixed rounding. -/
def Kept (c : F.Copy C C') (Y : Name → Option (Pledge p)) : Prop := ∀ a y, Y a = some y → c.Fixed c.func a ∧ c.rounding a = y
theorem plain_inner (x : Prog (F.setting C C').Hash (Hash.Ans _) α) : Asks (Plain Y) (Frame.inner (F := F) x) := .via (fun _ => by exact ⟨trivial, fun _ => trivial⟩) x
theorem plain_ideal {x named} (h : Plain (C := C) (C' := C') Y (.inl (.inr (.call x named (unmarked _))))) :
    Asks (Plain Y) (ideal' (F := F) (C := C) (C' := C') x named) := .map ⟨h, fun _ => trivial⟩
theorem plain_each {β : Type} [Zero β] (o : F.Order) {f : F.Index → F.Relay C C' β} (h : ∀ a : F.Index, a.val < o.size → Asks (Plain Y) (f a)) :
    Asks (Plain Y) (forEach o f) := .each fun a => by split_ifs with u; exacts [h a u, trivial]
theorem plain_start (j x) : Asks (Plain Y) (c.start X j x) := (plain_inner _).bind fun _ _ => trivial
theorem plain_make (c : F.Copy C C') (o rid) : Asks (Plain Y) (c.make o rid) := by
  simp only [Copy.make]
  split_ifs
  · split
    exacts [(plain_each o fun _ _ => (plain_ideal (by trivial)).map).bind fun _ => trivial, (plain_each o fun _ _ => (plain_ideal (by trivial)).map).map, trivial]
  · trivial
theorem plain_pass (h : Sure X c W) (k : Kept c Y) {j m n out} (u : c.runs j m = some n) (v : c.func.stand j m = .passed out) :
    Asks (Plain Y) (c.pass j n out) := by
  unfold Copy.pass
  split
  swap
  · trivial
  rename_i o rid o₁ o₂
  have last {x y} : Asks (Plain Y) (ideal' (F := F) (C := C) (C' := C') (.act n (.pass j x)) y >>= fun _ => pure ()) := (plain_ideal (by trivial)).bind fun _ => trivial
  dsimp only
  split_ifs with a
  swap
  · exact last
  refine (plain_each o fun i hi => (plain_ideal fun y e => ?_).map).bind fun _ => last
  obtain ⟨⟨rid', b, b₁, b₂, -⟩, -⟩ := h.fine.named n o o₁
  obtain rfl := Option.some.inj (o₂.symm.trans b₁)
  rw [← (k _ y e).2]
  simp only [Copy.rounding, o₁, o₂, b₂, i.2, dite_true, Fin.eta, Option.elim_some]
  refine Prod.ext (funext fun l => ?_) rfl
  simp only [Order.sumOfCells, Order.reply, h.shown j m n out o rid b i u v o₁ o₂ b₂ ⟨a, hi⟩]
theorem plain_move (h : Sure X c W) (k : Kept c Y) (x) (hx : ∀ a v, x ≠ .hash (.weights a v)) : Asks (Plain Y) (Copy.move N X x c) := by
  cases x with
  | hash z =>
    simp only [Copy.move]
    split_ifs
    · cases z
      exacts [(hx _ _ rfl).elim, .map ⟨trivial, fun _ => trivial⟩, .map ⟨trivial, fun _ => trivial⟩]
    · trivial
  | late x m =>
    simp only [Copy.move]
    split_ifs with u
    · refine Asks.bind ⟨?_, fun _ => trivial⟩ fun _ => (Asks.via ?_ _).bind fun _ => trivial
      · rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try trivial
        cases x <;> first | trivial | exact u.1.elim
      · rintro (z | z); exacts [⟨trivial, fun _ => trivial⟩, trivial]
    · trivial
  | key named short => simp only [Copy.move]; split_ifs; exacts [trivial, (plain_ideal (by trivial)).bind fun _ => trivial]
  | draw j => simp only [Copy.move]; split_ifs; exacts [trivial, (plain_inner _).map]
  | start j x =>
    rcases x with o | x
    swap
    · trivial
    simp only [Copy.move]
    by_cases sg : j ∈ p.signers o.crew
    · rw [if_pos sg]
      split
      · trivial
      refine (plain_start ..).bind fun ⟨b, f⟩ => ?_
      rcases b with _ | b
      · trivial
      dsimp only
      split_ifs
      exacts [(plain_ideal (by trivial)).bind fun _ => (plain_make ..).map, (plain_ideal (by trivial)).bind fun _ => (plain_ideal (by trivial)).bind fun _ => (plain_make ..).map]
    · rw [if_neg sg]
      refine (plain_start ..).bind fun ⟨b, f⟩ => ?_
      rcases b with _ | b
      exacts [trivial, (plain_make ..).map]
  | collect j m =>
    simp only [Copy.move]
    split
    · rename_i e v
      obtain ⟨n, u, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      split_ifs; exacts [(plain_pass h k u v).map, trivial]
    · trivial
  | fail j m => simp only [Copy.move]; split; exacts [(plain_ideal (by trivial)).map, trivial]
  | engine z =>
    cases z <;> simp only [Copy.move] <;> try exact (plain_inner _).map
    split_ifs
    · exact (plain_each _ fun _ _ => (Asks.forM (fun _ => (plain_ideal (by trivial)).bind fun _ => by trivial) _).bind fun _ =>
        (plain_ideal (by trivial)).bind fun _ => (plain_ideal (by trivial)).map).bind fun _ => trivial
    · exact (plain_inner _).map

end MoulinCores.Run.Soon
