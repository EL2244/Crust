import KeyMoves.Proof.EngineGates

/-! # The calls that the honest code of a working key makes, and what they give -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open SeedEngine.Setting (asks Has hashOnly reading collect)

section Asks
variable {Y Y' α β σ : Type} {A : Y → Type} {A' : Y' → Type} {P : Y → Prop} {P' : Y' → Prop}
/-- Each call meets `P`. -/
def Asks (P : Y → Prop) : Prog Y A α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks P (k b)
  | .ask x k => P x ∧ ∀ r, Asks P (k r)
namespace Asks
theorem pure (a : α) : Asks P (Pure.pure a : Prog Y A α) := trivial
theorem call {x : Y} (h : P x) : Asks P (call x : Prog Y A _) := ⟨h, fun _ => trivial⟩
theorem bind' {L : α → Prop} {p : Prog Y A α} {f : α → Prog Y A β} (h : Asks P p) (l : Leaves L p) (i : ∀ a, L a → Asks P (f a)) : Asks P (p >>= f) := by
  induction p with
  | ret a => exact i a l
  | draw d k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem bind {p : Prog Y A α} {f : α → Prog Y A β} (h : Asks P p) (i : ∀ a, Asks P (f a)) : Asks P (p >>= f) := by
  induction p with
  | ret a => exact i a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map (f : α → β) {p : Prog Y A α} (h : Asks P p) : Asks P (f <$> p) := h.bind (f := fun a => .ret (f a)) fun _ => trivial
theorem all (p : Prog Y A α) : Asks (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem via {p : Prog Y A α} {f : (x : Y) → Prog Y' A' (A x)} (h : Asks P p) (i : ∀ x, P x → Asks P' (f x)) : Asks P' (p.via f) := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (i x h.1).bind fun r => ih r (h.2 r)
theorem serve (p : Prog Y A α) {f : (x : Y) → σ → Prog Y' A' (A x × σ)} (i : ∀ x s, Asks P' (f x s)) (s : σ) : Asks P' (p.serve f s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b s
  | ask x k ih => exact (i x s).bind fun r => ih r.1 r.2
theorem each {n : ℕ} {f : Fin n → Prog Y A α} (h : ∀ i, Asks P (f i)) : Asks P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
end Asks
theorem leaves_seq {L : α → Prop} {L' : β → Prop} {p : Prog Y A α} {f : α → Prog Y A β} (l : Leaves L p) (i : ∀ a, L a → Leaves L' (f a)) : Leaves L' (p >>= f) := by
  induction p with
  | ret a => exact i a l
  | draw d k ih => exact fun b => ih b (l b)
  | ask x k ih => exact fun r => ih r (l r)
theorem leaves_imp {L L' : α → Prop} {p : Prog Y A α} (l : Leaves L p) (i : ∀ a, L a → L' a) : Leaves L' p := by
  induction p with
  | ret a => exact i a l
  | draw d k ih => exact fun b => ih b (l b)
  | ask x k ih => exact fun r => ih r (l r)
theorem leaves_fmap {L : α → Prop} {L' : β → Prop} {p : Prog Y A α} {f : α → β} (l : Leaves L p) (i : ∀ a, L a → L' (f a)) : Leaves L' (f <$> p) :=
  leaves_seq (f := fun a => .ret (f a)) l i
theorem leaves_any (p : Prog Y A α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_through {L : α → Prop} {p : Prog Y A α} (l : Leaves L p) (f : (x : Y) → Prog Y' A' (A x)) : Leaves L (p.via f) := by
  induction p with
  | ret a => exact l
  | draw d k ih => exact fun b => ih b (l b)
  | ask x k ih => exact leaves_seq (leaves_any (f x)) fun r _ => ih r (l r)
end Asks

section Engine
variable {G : SeedEngine.Setting} [G.Chosen]
/-- A reader has the key of its label. -/
def Holds : G.Ask → Prop | .inl _ => True | .inr r => Has r.1 r.2.2.key
omit [G.Chosen] in
theorem hashOnly_asks {α : Type} {P : G.Ask → Prop} (h : ∀ z, P (.inl z)) (p : Prog G.Hash (SeedEngine.Setting.Hash.Ans G) α) : Asks P (hashOnly p) :=
  (Asks.all p).via fun z _ => .call (h z)
omit [G.Chosen] in
theorem reading_holds (j : G.H) (P : G.Program) (p : G.Use → Prop) : Asks Holds (reading j P p) := by
  have all (l : List G.Use) (h : ∀ u ∈ l, Has j u.key) : Asks Holds (collect j P l) := by
    induction l with
    | nil => trivial
    | cons u l ih => exact (Asks.call (P := Holds) (x := .inr (j, P, u)) (h u (.head _))).bind fun _ => (ih fun u hu => h u (.tail _ hu)).map _
  exact (all _ fun u hu => (mem_filter.1 (mem_toList.1 hu)).2.1).map _
theorem asks_holds (X : G.Profile) (c : G.Call) (s : G.Real) : Asks Holds (asks X c s) := by
  have hash {α : Type} (p : Prog G.Hash (SeedEngine.Setting.Hash.Ans G) α) : Asks Holds (hashOnly p) := hashOnly_asks (fun _ => trivial) p
  cases c <;> simp only [asks]
  all_goals repeat' first
    | exact hash _ | exact reading_holds .. | exact Asks.pure _ | refine Asks.bind ?_ fun _ => ?_ | split
end Engine

variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {k most : ℕ} {ε : ℝ} {α : Type}
namespace Plan
variable (π) in
/-- The hash, reads under labels of `w` if `P` holds, and oracles that are no drawn labels. -/
def Tame (P : Prop) (w : Serving D g) : (Bytes ⊕ Act T) ⊕ π.Own → Prop
  | .inl (.inl _) => True
  | .inl (.inr x) => P ∧ ∃ m, (∃ p su U, x = .stream p su U (.other (π.label w m))) ∨ ∃ p su l, x = .link p su l (π.label w m)
  | .inr o => ∀ m, o.2 = .inr m → ¬ π.Drawn o.1 m
theorem fetch_tame (ok : π.Ok C k most ε) (w : Serving D g) (j) (m) (h : π.Drawn w m → ∀ a, m.key = .inr (.inl a) → ∃ l, a = s(j, l) ∧ l ≠ j ∧ l.val + 1 ∈ w.1.L) :
    Asks (π.Tame True w) (π.fetch w j m) := by
  have own (n : ¬ π.Drawn w m) : Asks (π.Tame True w) (π.own w (.inr m)) := .call (by rintro _ ⟨⟩; exact n)
  unfold fetch
  dsimp only
  split
  · exact (Asks.call ⟨trivial, m, .inl ⟨_, _, _, rfl⟩⟩).map _
  · rename_i a e
    split_ifs with c
    · exact (Asks.call ⟨trivial, m, .inr ⟨_, _, _, rfl⟩⟩).map _
    · exact own fun d => c (h d a e)
  · rename_i e e'
    refine own fun d => ?_
    rcases c : m.key with U | a | B
    exacts [e U c, e' a c, ok.keyed d B c]
theorem stream_tame (ok : π.Ok C k most ε) (w : Serving D g) (j) (u : (π.at' w).G.Use) (h : Has j u.key) : Asks (π.Tame True w) (π.stream w j u) := by
  have one : Asks (π.Tame True w) (π.fetch w j (.engine u)) := fetch_tame ok w j _ fun d a e => by
    have e : u.key = .inr (.inl a) := e
    rw [e] at h
    obtain ⟨l, rfl⟩ := Sym2.mem_iff_exists.1 h.1
    exact ⟨l, rfl, fun c => h.2 (by simp [c]), d.2 _ e l (Sym2.mem_mk_right ..)⟩
  cases u
  case seed rid U => exact one.bind fun _ => (fetch_tame ok w j (.round rid U) fun _ _ => nofun).bind fun _ => trivial
  all_goals exact one
variable (Q : ℕ) (key : KeyOnly.Key)
theorem move_tame (ok : π.Ok C k most ε) (x : π.Order) (s) : Asks (π.Tame True x.1.1) (π.move Q key x s) := by
  refine (Asks.serve _ ?_ _).map _
  rintro ((c | z) | z) e
  · refine (asks_holds ..).via ?_
    rintro (z | r) h
    exacts [.call nofun, stream_tame ok _ _ _ h]
  · exact (Asks.call trivial).map _
  · cases z
    case pads l =>
      dsimp only
      cases Option.map _ x.2 with
      | none => trivial
      | some y =>
        refine Asks.map _ (Asks.each fun i => fetch_tame ok x.1.1 y.1 (.pad l s(y.1, i)) fun d a e => ?_)
        cases e
        exact ⟨i, rfl, fun c => d.1 (by simp [c]), (d.2 i (Sym2.mem_mk_right ..)).2⟩
    all_goals exact (Asks.call nofun).map _
theorem move_hash {w : Serving D g} {x y} (h : (∃ z, x = .hash z) ∨ ∃ z, x = .engine (.hash z)) (s) : Asks (π.Tame False w) (π.move Q key ⟨⟨w, x⟩, y⟩ s) := by
  rcases h with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact ⟨nofun, fun _ => trivial⟩
  · exact ⟨nofun, fun _ => trivial⟩
variable (H : Bytes → Out)
theorem low_leaves (hH : Injective D.H) (rd) {P w} {c : π.Low α} (h : Asks (π.Tame P w) c) {s : Moves T} (r : Reach D C s.1.1) :
    Leaves (fun o => Next D C s.1 o.2.1 ∧ o.2.2 = s.2) (c.serve (π.low C H rd) s) := by
  induction c generalizing s with
  | ret a => exact ⟨.refl r, rfl⟩
  | draw d k ih => exact fun b => ih b (h b) r
  | ask x k ih =>
    refine leaves_seq (L := fun o => Next D C s.1 o.2.1 ∧ o.2.2 = s.2) ?_ fun o e => leaves_imp (ih o.1 (h.2 _) e.1.reach)
      fun _ e' => ⟨e.1.trans e'.1, e'.2.trans e.2⟩
    rcases x with (z | x) | z
    · exact ⟨.refl r, rfl⟩
    · refine leaves_through (leaves_imp (leaves_act s) fun o e => ⟨e.next hH r, ?_⟩) _
      have hd : x.handed s.2 = s.2 := by obtain ⟨-, m, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩ := h.1 <;> rfl
      rcases e with rfl | ⟨_, -, rfl⟩
      exacts [rfl, hd]
    · exact leaves_fmap (leaves_any _) fun _ _ => ⟨.refl r, rfl⟩
/-- For each way to read the table, the results of a call meet `After`. -/
theorem left_after (hH : Injective D.H) (ok : π.Ok C k most ε) (rd) (c : π.Call) {s : π.Left} (r : Reach D C s.2.1.1.1) :
    Leaves (fun o => π.After C s.2 c o.1 o.2.2) (π.left C Q key H rd c s) := by
  rcases c with (z | x) | x
  · exact rfl
  · refine leaves_fmap (L := fun o => Gives D C x s.2.1 (o.1.1, o.2)) ?_ fun _ e => ⟨e, rfl⟩
    simp only [honest, pass, serve_map, serve_call]
    exact leaves_fmap (leaves_through (leaves_act _) _) fun _ e => e
  · refine leaves_fmap (low_leaves H hH _ (P := True) (w := x.1.1) ((move_tame Q key ok x _).map _) r) fun _ e => ⟨e.1, e.2, rfl⟩
end Plan

end KeyMoves.OnEngine
