import Refine.Freshet.Proof.Game.Joint
import Refine.Freshet.Proof.Game.Dealt
/-! # The relation between the code's run and the reduction's run -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

variable (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (k : Pairs Y)
/-- The Rust table and holding of party i beside the note of the reduction and the model's state. -/
structure HeldRel (m : Views.State Y.St) (i : Party Y) (T : table.Table) (h : holding.Holding) (n : Note Y) : Prop where
  (honest : i ∉ Y.C) (good : TableGood T) (own : HoldingGood (tableOf T) h) (tab : h.tab = T.tab) (table : tableOf T = n.T)
  (laid : Laid a m n.T) (holding : holdingOf h = holds m i n.o n.T n.marks)
  (tabs : ∀ κ < Y.count, m.tabs i κ = some (fix 64 n.T.tab, Y.entries n.T.bytes κ))
  (first : ∀ p, match n.sent false p with
    | none => m.v1 i p = none
    | some u => ∃ Φ d, m.locks p = some Φ ∧ n.T.placeOf u.1 = .ok p ∧ d = g (.g (.digest (n.T.tab ++ u.1))) ∧ u.2.1 = .ofFn d ∧
        u.2.2 = firstVote C.base g Φ n.o p i d ∧ m.v1 i p = some (u.1, d, fix 32 u.2.2))
  (second : ∀ p, match n.sent true p with
    | none => m.v3 i p = none
    | some u => ∃ Φ, m.locks p = some Φ ∧ m.v3 i p = some u.1 ∧ u.2.2 = secondVote C.base g m n.T n.o Φ i p
        (g (.g (.digest (n.T.tab ++ u.1)))) (sampleInBall (g (.h (take 48 (g (.h (u.2.1 ++ w1Encode (n.T.entry p).w1))))))))
  (marked : ∀ final p u, n.sent final p = some u →
    n.T.placeOf u.1 = .ok p ∧ ((n.marks final)[p]! = zeros 64 → u.2.1 = zeros 64))
/-- The three states agree, as long as the reduction has noted no forgery and no meeting. -/
structure Rel (s : State Y) (t : Notes Y) (m : Views.State Y.St) : Prop where
  (ok : Y.Ok) (running : ¬ t.Stopped) (whole : s.broke = false) (shaped : Shaped m)
  (dealing : s.model.keys = m.keys ∧ s.model.nonces = m.nonces ∧ s.model.locks = m.locks)
  (keys : t.keys = fun κ => (m.keys κ).map (·.t)) (shown : ∀ κ, t.shown κ ↔ (m.nonces κ 0).isSome)
  (dealt : ∀ p, t.dealt p ↔ (m.locks p).isSome) (members : s.members.map membersOf = t.members)
  (listed : ∀ l ∈ t.members, l.frame = .ofFn Y.frame ∧ l.hash.length = 64 ∧ l.keys.length = 1952 * Y.s.n ∧
    ∀ i ∉ Y.C, keyAt l.keys i = (k i).1)
  (held : ∀ i, match s.held i, t.held i with
    | some x, some n => HeldRel C g a m i x.1 x.2 n
    | none, none => (∀ κ, m.tabs i κ = none) ∧ (∀ p, m.v1 i p = none) ∧ ∀ p, m.v3 i p = none
    | _, _ => False)
  (votes : ∀ i p M, ((∃ u, m.v1 i p = some (M, u)) → (i, false, M) ∈ s.votes) ∧ (m.v3 i p = some M → (i, true, M) ∈ s.votes))
  (signed : ∀ i b, (i, b) ∈ t.signed → Reserved i b → ∃ l ∈ t.members, ∃ n ∈ t.held i,
    b = stringOf l i (vouchBody l n.T.tab n.T.terms) ∨
      ∃ p M d c, m.v1 i p = some (M, d, c) ∧ n.T.placeOf M = .ok p ∧ d = g (.g (.digest (n.T.tab ++ M))) ∧
        b = stringOf l i (statement n.T.tab (.ofFn c) M))
  (sound : ¬ s.fooled)
  (sent : ∀ i final M, (i, final, M) ∈ s.votes → ∃ n ∈ t.held i, ∃ u ∈ n.sent final (Y.view M), u.1 = M)
  (plains : ∀ i final p, (i, final, p) ∈ s.plains → ∃ n ∈ t.held i, n.sent final p = none ∧ (n.marks final)[p]! = plain)
/-- No party has voted twice. -/
theorem Rel.once {C : Calls Y} {g a k s t m} (r : Rel C g a k s t m) : ¬ s.Twice := by
  rintro ⟨i, final, M, h, c | ⟨M', ne, c, e⟩⟩ <;> obtain ⟨n, hn, u, hu, rfl⟩ := r.sent i final _ h
  · obtain ⟨n', hn', z, -⟩ := r.plains i final _ c
    cases hn.symm.trans hn'; cases hu.symm.trans z
  · obtain ⟨n', hn', u', hu', rfl⟩ := r.sent i final _ c
    cases hn.symm.trans hn'; rw [e] at hu'; cases hu.symm.trans hu'; exact ne rfl
/-- A program of the reduction, run on the model's steps and the signers over the table g. -/
def below {α : Type} (p : Below Y (α × Notes Y)) (m : Views.State Y.St) : PMF ((α × Notes Y) × Views.State Y.St) :=
  Common.fixed g (p.serve (under a k) m)
/-- The reduction answers the move y as the code does, or it stops. -/
def Follows (x : setting.Setting) (y : Move Y) : Prop := ∀ s t m, Rel C g a k s t m →
  Coupled (fun u v => v.1.2.Stopped ∨ u.1 = v.1.1 ∧ Rel C g a k u.2 v.1.2 v.2) 1 0
    (Common.fixed g (@host _ Y (C.X (C.O g a)) x a k y s)) (below g a k (relay C.base a (fun i => (k i).1) y t) m)
section Programs
omit [Lock]
variable {Q α β : Type} {R : Q → Type} (f : (x : Q) → R x)
theorem fixed_then (p : Prog Q R α) (c : α → Prog Q R β) :
    Common.fixed f (p >>= c) = (Common.fixed f p).bind fun a => Common.fixed f (c a) := Refine.Nilas.Code.fixed_bind f p c
theorem fixed_over (j : α → β) (p : Prog Q R α) : Common.fixed f (j <$> p) = (Common.fixed f p).map j := fixed_then f p _
theorem fixed_now (v : α) : Common.fixed f (pure v : Prog Q R α) = PMF.pure v := rfl
theorem fixed_draw (p : PMF α) : Common.fixed f (sample p : Prog Q R α) = p := PMF.bind_pure p
/-- The same draw on both sides. -/
theorem coupled_maps {γ : Type} {Rel : β → γ → Prop} (p : PMF α) {u : α → β} {v : α → γ} (h : ∀ x, Rel (u x) (v x)) :
    Coupled Rel 1 0 (p.map u) (p.map v) := Refine.Nilas.Code.coupled_each p fun x => Coupled.pure (h x)
/-- A property of all results of a program holds under each host. -/
theorem leaves_served {Q' σ : Type} {R' : Q' → Type} (h : (x : Q') → σ → Prog Q R (R' x × σ)) {P : α → Prop} {p : Prog Q' R' α}
    (hp : Leaves P p) (s : σ) : ∀ r ∈ (Common.fixed f (p.serve h s)).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hp
  | draw l c ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) s r hb
  | ask x c ih =>
    intro r hr
    rw [Prog.serve, Refine.Nilas.Code.fixed_bind] at hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b.1 (hp b.1) b.2 r hb
end Programs

theorem below_pure {α : Type} (v : α × Notes Y) (m) : below g a k (pure v) m = PMF.pure (v, m) := rfl
theorem below_bind {α β : Type} (p : Below Y β) (f : β → Below Y (α × Notes Y)) (m) : below g a k (p >>= f) m =
    (Common.fixed g (p.serve (under a k) m)).bind fun r => below g a k (f r.1) r.2 := by
  rw [below, serve_seq, fixed_then]; rfl
theorem below_map {α β : Type} (p : Below Y β) (f : β → α × Notes Y) (m) : below g a k (f <$> p) m =
    (Common.fixed g (p.serve (under a k) m)).map fun r => (f r.1, r.2) := by
  rw [below, serve_map, fixed_over]
theorem serve_ask (y : Views.Move Y.St) (m) : (ask y).serve (under a k) m = Views.step Y.St a y m := serve_call ..
theorem serve_askG (z : Views.GIn Y.St) (m) : Common.fixed g ((askG z).serve (under a k) m) = PMF.pure (g (.g z), m) := rfl
theorem serve_askH (b : Bytes) (m) : Common.fixed g ((askH b).serve (under a k) m) = PMF.pure (g (.h b), m) := rfl
theorem serve_viaH {α : Type} (p : P α) (m) :
    Common.fixed g ((p.via askH).serve (under a k) m) = (Common.fixed g (onH p)).map (·, m) := by
  induction p with
  | ret v => exact (PMF.pure_map (·, m) v).symm
  | draw l c ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x c ih => exact ih _
/-- Programs that each give one value and keep the model's state. -/
theorem serve_each {α : Type} {n : ℕ} {p : Fin n → Below Y α} {v : Fin n → α} {m}
    (h : ∀ j, Common.fixed g ((p j).serve (under a k) m) = PMF.pure (v j, m)) :
    Common.fixed g ((each n p).serve (under a k) m) = PMF.pure (v, m) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, m)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, serve_seq, fixed_then, h, PMF.pure_bind, serve_seq, fixed_then, ih fun j => h j.succ, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, m)) (Fin.cons_self_tail v)
theorem below_askSign (i : Party Y) (b reply : Bytes) (t : Notes Y) (m) : below g a k (askSign i b reply t) m =
    (Common.fixed g (onH (Y.K.sign (k i).2 b))).map fun σ =>
      ((some (.ok (reply, σ)), { t with signed := (i, b) :: t.signed }), m) := by
  rw [askSign, below_map, serve_call, under, fixed_over, PMF.map_comp]; rfl
/-- The test of a list gives the verdict of the code's Verify, and notes a forgery if an honest party passes on a new string. -/
theorem below_verifyAll (l : Members) (list : Bytes) (who : List ℕ) (body : Party Y → Bytes) (t : Notes Y) (m) :
    ∃ f, below g a k (verifyAll a l list who body t) m = PMF.pure
      ((∀ j : Party Y, j.val + 1 ∈ who → (C.O g a).verify 65 (keyAt l.keys j) (stringOf l j (body j))
        (signature Y.s list (who.idxOf (j.val + 1))) = true, { t with forged := f }), m) ∧
      (f = none → ∀ j ∉ Y.C, j.val + 1 ∈ who → (C.O g a).verify 65 (keyAt l.keys j) (stringOf l j (body j))
        (signature Y.s list (who.idxOf (j.val + 1))) = true → (j, stringOf l j (body j)) ∈ t.signed) := by
  have e := serve_each g a k (m := m) (p := fun j : Party Y => if j.val + 1 ∈ who then (Y.K.check a (keyAt l.keys j)
    (stringOf l j (body j)) (signature Y.s list (who.idxOf (j.val + 1)))).via askH else pure True)
    (v := fun j => j.val + 1 ∈ who → (C.O g a).verify 65 (keyAt l.keys j) (stringOf l j (body j))
      (signature Y.s list (who.idxOf (j.val + 1))) = true) fun j => by
    by_cases c : j.val + 1 ∈ who
    · rw [if_pos c, serve_viaH, C.verify, PMF.pure_map]; simp only [c, forall_const]
    · rw [if_neg c]; simp only [c, false_imp_iff]; rfl
  refine ⟨_, by rw [verifyAll, below_bind, e, PMF.pure_bind, below_pure], fun h j hj hw hv => ?_⟩
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) j (List.mem_finRange j)
  by_contra c
  exact this (@decide_eq_true _ (_) ⟨hj, hw, fun _ => hv, c⟩)
/-- A reduction that has stopped stays so. -/
theorem stays (y : Move Y) {t : Notes Y} (h : t.Stopped) (m) :
    ∀ r ∈ (below g a k (relay C.base a (fun i => (k i).1) y t) m).support, r.1.2.Stopped := by
  refine leaves_served g (under a k) (P := fun r : y.Reply × Notes Y => r.2.Stopped) ?_ m
  rcases y with (b | z) | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact fun _ => h
  · exact fun _ => h
  · rintro (_ | _) <;> exact h
  · rintro (_ | _) <;> exact h
  · exact fun _ => h
  · rw [relay, if_neg fun c => c.1 h]; exact h
  · rw [relay]; split
    · rw [if_neg fun c => c.1 h]; exact h
    · exact h
  · rw [relay]; split
    · rw [if_neg fun c => c.1 h]; exact h
    · exact h
  · rw [relay]; split
    · rw [if_neg fun c => c.1 h]; exact h
    · exact h
  · rw [relay]; show Notes.Stopped (Prod.snd _); split
    · split
      · exact h
      · split
        · exact h
        · split
          · exact .inr trivial
          · exact h
    · exact h
  · rw [relay, if_neg fun c => c.1 h]; exact h

end Refine.Freshet.Code
