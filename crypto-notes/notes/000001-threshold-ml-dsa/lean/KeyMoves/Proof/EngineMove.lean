import KeyMoves.Proof.EngineFetch

/-! # Both forms of a move under fixed oracles -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical SeedEngine.Keyed.Proof
open SeedEngine.Setting (Has hiddenKeys asks give engine Answers)
open MoulinTables.Run.Frame (turn)

section General
variable {Y Y' α σ τ ι : Type} {A : Y → Type} {A' : Y' → Type}
theorem fixed_serve' (f : (y : Y') → A' y) (k : (x : Y) → σ → Prog Y' A' (A x × σ)) (p : Prog Y A α) (s : σ) :
    fixed f (p.serve k s) = lawWith (fun x s => fixed f (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l q ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x q ih => exact (fixed_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
/-- A host that answers the calls of a program without a change of its state. -/
theorem law_still {P : Y → Prop} {h : (y : Y') → τ → PMF (A' y × τ)} {k : (x : Y) → Prog Y' A' (A x)} {v : (x : Y) → A x} {t : τ}
    (e : ∀ x, P x → lawWith h (k x) t = .pure (v x, t)) {p : Prog Y A α} (a : Asks P p) : lawWith h (p.via k) t = (fixed v p).map (·, t) := by
  induction p with
  | ret b => exact (PMF.pure_map (·, t) b).symm
  | draw l q ih => simp only [Prog.via, lawWith, fixed, PMF.map_bind]; exact congrArg l.bind (funext fun b => ih b (a b))
  | ask x q ih =>
    show lawWith h (_ >>= _) t = _
    simp only [lawWith_seq, e x a.1, PMF.pure_bind]
    exact ih _ (a.2 _)
theorem law_served {P : Y → Prop} {h : (y : Y') → τ → PMF (A' y × τ)} {k : (x : Y) → σ → Prog Y' A' (A x × σ)} {k' : (x : Y) → σ → PMF (A x × σ)} {t : τ}
    (e : ∀ x s, P x → lawWith h (k x s) t = (k' x s).map (·, t)) {p : Prog Y A α} (a : Asks P p) (s) :
    lawWith h (p.serve k s) t = (lawWith k' p s).map (·, t) := by
  induction p generalizing s with
  | ret b => exact (PMF.pure_map (·, t) (b, s)).symm
  | draw l q ih => simp only [Prog.serve, lawWith, PMF.map_bind]; exact congrArg l.bind (funext fun b => ih b (a b) s)
  | ask x q ih =>
    show lawWith h (_ >>= _) t = _
    simp only [lawWith_seq, e x s a.1, lawWith, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (a.2 _) r.2)
theorem asks_of_calls {o : Y → Bool} {p : Prog Y A α} (c : p.Calls o 0) : Asks (fun y => o y = false) p := by
  induction p with
  | ret => trivial
  | draw l q ih => exact fun b => ih b (c b)
  | ask x q ih =>
    have hx : o x = false := by have := c.1; cases d : o x <;> simp_all
    exact ⟨hx, fun r => ih r (by simpa [hx] using c.2 r)⟩
theorem fixed_gather {V : ι → Type} (f : (y : Y) → A y) (d : (i : ι) → V i) {x : (i : ι) → Prog Y A (V i)} {v : (i : ι) → V i} (e : ∀ i, fixed f (x i) = .pure (v i))
    (l : List ι) : fixed f (gather d x l) = .pure fun i => if i ∈ l then v i else d i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [gather, fixed_bind, e, PMF.pure_bind, fixed_map, ih, PMF.pure_map]
    refine congrArg _ (funext fun i => ?_)
    by_cases c : i = a
    · subst c; simp
    · simp [c]
theorem fixed_all [Fintype ι] {V : ι → Type} (f : (y : Y) → A y) (d : (i : ι) → V i) {x : (i : ι) → Prog Y A (V i)} {v : (i : ι) → V i}
    (e : ∀ i, fixed f (x i) = .pure (v i)) : fixed f (gather d x univ.toList) = .pure v := by simp [fixed_gather f d e]
theorem law_each {h : (y : Y) → τ → PMF (A y × τ)} {t : τ} {n : ℕ} {x : Fin n → Prog Y A α} {v : Fin n → α} (e : ∀ i, lawWith h (x i) t = .pure (v i, t)) :
    lawWith h (each n x) t = .pure (v, t) := by
  induction n with
  | zero => exact congrArg (fun y => PMF.pure (y, t)) (funext fun i => i.elim0)
  | succ n ih => simp only [each_succ, lawWith_seq, e, PMF.pure_bind, ih fun i => e i.succ, lawWith_pure]; exact congrArg (fun y => PMF.pure (y, t)) (Fin.cons_self_tail v)
end General

/-- A reader is the party that moves, and has the key of its label. -/
theorem asks_mover {G : SeedEngine.Setting} [G.Chosen] {X : G.Profile} {o : Option G.H} {c : G.Call} (hc : Mover o c) (s : G.Real) :
    Asks (fun y => ∀ r, y = .inr r → o = some r.1 ∧ Has r.1 r.2.2.key) (asks X c s) := by
  have := asks_reads (X := X) (c := c) (s := s) (n := 0) (o := Sum.elim (fun _ => false) fun r => ¬ (o = some r.1 ∧ Has r.1 r.2.2.key)) (fun _ => rfl)
    fun i P p w => reading_zero fun u hu _ => by
      have : o = some i := by cases w <;> first | exact hc | exact hc.elim
      simp [this, hu]
  have := asks_of_calls this
  generalize asks X c s = p at this
  induction p with
  | ret => trivial
  | draw l q ih => exact fun b => ih b (this b)
  | ask x q ih => exact ⟨by rintro r rfl; simpa using this.1, fun r => ih r (this.2 r)⟩

namespace Plan
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {k most : ℕ} {ε : ℝ} (o : (z : π.Z) → π.ZV z) (Q : ℕ) (key : KeyOnly.Key) (H : Bytes → Out)
  {z : State T × Named T} {S : Set (Serving D g)}
def hashes (w : Serving D g) (y : (π.at' w).G.Hash) : SeedEngine.Setting.Hash.Ans _ y := o (.inr ⟨w, .inl (.inl y)⟩)
def tables (w : Serving D g) (y : MoulinTables.Wire.Table (π.at' w).F.R) : y.Val := o (.inr ⟨w, .inl (.inr y)⟩)
/-- The streams that a party reads. -/
def streams (z : State T × Named T) (w : Serving D g) (j : (π.at' w).p.Party) : (π.at' w).G.Answers
  | .seed rid U => let a := fetched o z w j (.engine (.seed rid U)); (({ a.1.1 with round := fetched o z w j (.round rid U) }, a.1.2), a.2)
  | u => fetched o z w j (.engine u)
def pads (z : State T × Named T) (w : Serving D g) (j : (π.at' w).p.Party) (l : MoulinTables.Wire.Label (π.at' w).p) (a : Sym2 (π.at' w).p.Party) :
    l.Msg (π.at' w).F.R := if h : j ∈ a then fetched o z w j (.pad l s(j, Sym2.Mem.other h)) else 0
/-- The points that a party forms. -/
def formed (w : Serving D g) (y : π.Loaded w) : (π.at' w).p.Party × (π.at' w).Share :=
  (y.1, y.2.elim (fun d => π.forms.share _ d.1 d.2 y.1) fun n => (π.at' w).filled key n y.1)
theorem law_move (hH : Injective D.H) (ok : π.Ok C k most ε) (r : Reach D C z.1) {w : Serving D g} {x} (y : Option (π.Loaded w)) (hx : (π.at' w).By (y.map (·.1)) x)
    (l : ∀ b ∈ y, w ∈ S ∧ (∃ s, z.1.Admits D (π.place w b.1) (w.1.su D) s (b.1.val + 1)) ∧ (z.2.seeds (w.1.su D)).isSome) (s κ) :
    let s₁ := Team.taken (y.map (formed key w)) s
    lawWith (lowAt C o H z S) (π.move Q key ⟨⟨w, x⟩, y⟩ s) (z, κ) =
      (lawWith (Team.under' H (tables o w) (fun c e => fixed (hashes o w) ((asks (π.at' w).X.profile c e).via
        (give fun _ => y.elim (Classical.arbitrary _) fun b => streams o z w b.1))) (y.elim 0 fun b => pads o z w b.1))
        (turn Q ((π.at' w).F.mailPorts _ _) key 0 x s₁.1) s₁.2).map fun r => ((r.1.1, r.1.2, r.2), z, κ) := by
  intro s₁
  rw [move, lawWith_map]
  refine (congrArg (PMF.map _) (law_served (fun c e (hc : Team.foreign (y.map (·.1)) c = false) => ?_) (asks_of_calls (Team.turn_own Q key hx _)) _)).trans
    (by rw [PMF.map_comp]; rfl)
  rcases c with (c | c) | c
  · let v : (q : (π.at' w).G.Ask) → SeedEngine.Setting.Ask.Ans _ q := fun
      | .inl q => hashes o w q | .inr q => (y.elim (Classical.arbitrary _) fun b => streams o z w b.1 : (π.at' w).G.Answers) q.2.2
    refine (law_still (v := v) (fun q hq => ?_) (asks_mover (o := y.map (·.1)) (by simpa [Team.foreign] using hc) e)).trans
      (congrArg _ (fixed_via _ _ v (by rintro (q | q) <;> rfl) _).symm)
    rcases q with q | ⟨j, P, u⟩
    · exact law_own ..
    obtain ⟨a, hu⟩ := hq _ rfl
    obtain ⟨b, rfl, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨l₁, ⟨sx, l₂⟩, l₃⟩ := l b rfl
    have one (m) (hm) := law_fetch o H hH ok r l₁ l₂ l₃ m hm κ
    cases u
    case seed rid U =>
      have a := one (.engine (.seed rid U)) (by rintro _ ⟨⟩; exact hu)
      have b := one (.round rid U) (by rintro _ ⟨⟩; exact hu)
      simp only [stream, lawWith_seq, a, b, PMF.pure_bind, lawWith_pure]; rfl
    case join a₁ a₂ a₃ => exact one (.engine (.join a₁ a₂ a₃)) nofun
    case pad a₁ a₂ a₃ => exact one (.engine (.pad a₁ a₂ a₃)) nofun
    case verdict a₁ a₂ a₃ => exact one (.engine (.verdict a₁ a₂ a₃)) nofun
    case cover a₁ a₂ a₃ => exact one (.engine (.cover a₁ a₂ a₃)) nofun
  · exact (lawWith_map ..).trans (by rw [pass, lawWith_call]; exact (PMF.pure_map ..).trans (PMF.pure_map (·, (z, κ)) _).symm)
  · cases c
    case pads lb =>
      rcases y with _ | b
      · exact (PMF.pure_map (·, (z, κ)) _).symm
      obtain ⟨l₁, ⟨sx, l₂⟩, l₃⟩ := l b rfl
      exact (lawWith_map ..).trans (by
        rw [law_each fun i => law_fetch o H hH ok r l₁ l₂ l₃ (.pad lb s(b.1, i)) nofun κ]; exact (PMF.pure_map ..).trans (PMF.pure_map (·, (z, κ)) _).symm)
    all_goals exact (lawWith_map ..).trans (by rw [law_own]; exact (PMF.pure_map ..).trans (PMF.pure_map (·, (z, κ)) _).symm)
/-- Hidden streams and pieces `υ` of the system. -/
def inner (w : Serving D g) := (π.at' w).turned (fun u => drawn o w (.engine u), fun y => drawn o w (.round y.1 y.2))
theorem fixed_mail (w : Serving D g) (x s) : fixed o (((π.at' w).stepMail Q key H x s).via (π.atOwn w)) =
    (lawWith (Team.under' H (tables o w) (fun c e => fixed (hashes o w) (engine (π.at' w).X.profile c e)) fun l a => drawn o w (.pad l a))
      ((π.at' w).host Q key ((π.at' w).F.mailPorts _ _) true (fun rid U => (inner o w).2 (rid, U)) x s.1) { s.2 with hid := (inner o w).1.table }).map
        fun r => (r.1.1, r.1.2, r.2) := by
  rw [fixed_via o (π.atOwn w) (fun y => o (.inr ⟨w, y⟩)) fun _ => rfl, Team.stepMail, fixed_bind, fixed_all _ _ (v := fun u => drawn o w (.engine u)) fun _ => rfl,
    PMF.pure_bind, fixed_bind, fixed_all _ _ (v := fun y => drawn o w (.round y.1 y.2)) fun _ => rfl, PMF.pure_bind, fixed_map, fixed_serve']
  congr 2
  funext c e
  rcases c with (c | c) | c
  · exact fixed_via _ _ _ (fun _ => rfl) _
  · rfl
  · cases c
    case pads l => exact (fixed_map ..).trans (by rw [fixed_all _ _ (v := fun a => drawn o w (.pad l a)) fun _ => rfl]; exact PMF.pure_map ..)
    all_goals rfl
end Plan

end KeyMoves.OnEngine
