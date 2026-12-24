import RobustTables.Witness.Joined.Forms

/-! # Joined accounts at work: an honest prover and its holders among four -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Finset Function Classical Common RobustTools Groups
open RobustTools.Checks (depth Straight Sound talk)
open RobustTools.Accounting (masked)
open RobustTools.Proof.Form (affine affine_const affine_at)
open RobustTools.Witness.Proving (setting fine hands fit wire far pts talk_sends)

namespace Session
section General
variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} {Q σ : Type} {R : Q → Type}
  (j : H) (st : G.Dg) (sm : G.Sm) (S : Statement G.toChecks) (h : H → G.Hand)
/-- The points of `Δ` for the message `t`, from the streams of masks. -/
def points (t : G.Talk) : G.Masks → H → G.veils.Vals := fun w l c => delta S t c (masked w j st (spread S) l (h l) c)
/-- The listed holders answer on the points `y`. -/
def asks (y : G.Masks → H → G.veils.Vals) : List H → Prog (Q ⊕ Act G) (Two R Act.Ans) (List G.veils.Vals)
  | [] => .ret []
  | l :: ls => .ask (.inr (.answer j sm l y)) fun m => (asks y ls).bind fun ms => .ret (m :: ms)
/-- `j` proves the statement, and if it sends a message the listed holders answer. -/
def session (ls : List H) : Prog (Q ⊕ Act G) (Two R Act.Ans) (Option G.Talk × List G.veils.Vals) :=
  .ask (.inr (.prove j st S h)) fun o => match o with
    | some t => (asks j sm (points j st S h t) ls).bind fun ms => .ret (o, ms)
    | none => .ret (o, [])
variable {j st sm S h} {hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)} {g : (x : Q) → σ → PMF (R x × σ)}

theorem asks_fair {y : G.Masks → H → G.veils.Vals} (ls : List H) (L : Log G) (s : σ) (fair : ¬ L.foul) (one : ∀ y', L.first j sm = some y' → y' = y)
    (good : ∀ l ∈ ls, ∀ L' : Log G, L'.proved = L.proved → (∀ y', L'.first j sm = some y' → y' = y) → ¬ L'.Fouls (.answer j sm l y)) :
    ∀ r ∈ (lawWith g ((asks j sm y ls).serve (ideal hash) L) s).support, ¬ r.1.2.foul := by
  induction ls generalizing L s with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]; exact fair
  | cons l ls ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨u, -, ha⟩ := mem_lawWith_seq.1 ha
    obtain rfl := mem_lawWith_pure.1 ha
    rw [show Prog.bind = bind from rfl, serve_seq] at hr
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine ih _ _ (fun k => ?_) (fun y' e => ?_) (fun l' hl => ?_) z hz
    · exact Or.elim k fair (good l (by simp) L rfl one)
    · simpa using e.symm
    · exact good l' (by simp [hl])

theorem session_fair (ls : List H) (hl : ∀ l ∈ ls, l ∉ G.corrupt) (ok : ¬ (Log.start : Log G).Fouls (.prove j st S h)) (s : σ) :
    ∀ r ∈ (lawWith g ((session j st sm S h ls).serve (ideal hash) .start) s).support, ¬ r.1.2.foul := by
  intro r hr
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨o, s'⟩, -, ha⟩ := mem_lawWith_seq.1 ha
  obtain rfl := mem_lawWith_pure.1 ha
  cases o with
  | none => rw [mem_lawWith_pure.1 hr]; exact fun k => k.elim id ok
  | some t =>
    dsimp only at hr
    rw [show Prog.bind = bind from rfl, serve_seq] at hr
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine asks_fair ls _ _ (fun k => ?_) (fun _ e => ?_) (fun l k L' e one => ?_) z hz
    · exact Or.elim k id ok
    · cases e
    rintro (c | ⟨y', e', ne⟩ | c)
    · exact hl l k c
    · exact ne (one y' e')
    · rw [if_neg fun c => ok (.inl c)] at c
      exact c ⟨st, S, h, t, by simp [e], 0, fun c => SeedEngine.Points.Shares.const .., fun _ _ _ => (add_zero _).symm⟩
end General

local instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
/-- In one ring the form `u v² = k³` of degree three. The input for `u v` and the row both take `v` as their shared factor, so one level folds them. In the other ring the row
`u = k`, with no product. -/
def cube (k : ZMod 8380417) : Statement setting.toChecks
  | true => ⟨[(·.2 1)], [⟨⟨[], 0⟩, fun _ => (·.2 0)⟩], 1, [⟨⟨[], fun _ => -k ^ 3⟩, fun _ => (·.2 0)⟩], [2]⟩
  | false => ⟨[], [], 0, [⟨⟨[], fun v => v.1.2 0 - k⟩, 0⟩], []⟩
theorem cube_true (k : ZMod 8380417) : spread (cube k) true = ⟨[⟨[((·.2 0), (·.2 1))], 0⟩], 1, [⟨[((·.2 0), (·.1.2 1))], fun _ => -k ^ 3⟩], [2]⟩ := rfl
theorem cube_false (k : ZMod 8380417) : spread (cube k) false = ⟨[], 0, [⟨[], fun v => v.1.2 0 - k⟩], []⟩ := rfl
theorem cube_depth (k : ZMod 8380417) : depth (spread (cube k)) = 1 := by simp [depth, cube_true, cube_false]
theorem cube_count (k : ZMod 8380417) : (cube k true).count = 1 ∧ (spread (cube k) true).products.length = 2 := ⟨rfl, rfl⟩

theorem cube_fair (a : ZMod 8380417) : ¬ (Log.start : Log setting).Fouls (.prove 1 () (cube (2 + a)) (hands a a)) := by
  have one (c : Bool) := (fine.1 c).1
  have x : pts.x 1 = 2 := by simp [pts]; norm_num
  rintro (c | c | c)
  · simp at c
  · exact c rfl
  refine c ⟨fun c => ?_, fun c y hy => ?_, (cube_depth _).le.trans one_le_two, fun c y hy => ?_,
    fun c => ⟨by cases c <;> simp [cube_true, cube_false], fit a a c, fun _ _ => ⟨_, rfl⟩⟩⟩
  · cases c
    · exact ⟨one_le_two, (if_pos rfl).mpr rfl⟩
    · refine ⟨le_rfl, (if_neg nofun).mpr ⟨fun b hb => ?_, one_lt_two⟩⟩
      obtain rfl := List.mem_singleton.1 hb
      decide
  · cases c <;> simp only [Claim.all, cube_true, cube_false, List.mapIdx_nil, List.mapIdx_cons, List.nil_append, List.cons_append, List.zipIdx_cons,
      List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    · subst hy
      exact ⟨by simp, RobustTools.Proof.Form.mem_sub (M := affine (setting.forms false) ℕ) (wire false 0) (affine_const (one false) (2 + a))⟩
    · rcases hy with rfl | rfl
      · exact ⟨fun z hz => by obtain rfl := List.mem_singleton.1 hz; exact ⟨wire _ 0, wire _ 1⟩,
          RobustTools.Proof.Form.mem_sub (M := affine (setting.forms true) ℕ) (affine_const (one true) 0) (affine_at _ 0)⟩
      · exact ⟨fun z hz => by obtain rfl := List.mem_singleton.1 hz; exact ⟨affine_at _ 0, wire _ 1⟩, affine_const (one _) _⟩
  · rw [(firstPart _).1, RobustTools.Proof.Account.wires_first]
    cases c <;> simp only [Claim.all, cube_true, cube_false, List.mapIdx_nil, List.mapIdx_cons, List.nil_append, List.cons_append, List.zipIdx_cons,
      List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    · subst hy; simp [Quad.eval, hands, x]
    · rcases hy with rfl | rfl <;> simp [Quad.eval, Quad.less, hands, cube_true, x]
      ring
end Session
open Session
local instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- **An honest joined account, with no foul.** If the call of an honest prover keeps its promises and honest holders answer on the points of its message, then under each hash the
simulation marks no foul and has the distribution of the honest steps. -/
theorem joined_view_played {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} (ok : G.Fine) {Q : Type} {R : Q → Type} (E : Env Q R) (hash j st sm S h)
    (ls : List H) (hl : ∀ l ∈ ls, l ∉ G.corrupt) (fair : ¬ (Log.start : Log G).Fouls (.prove j st S h)) :
    let A := session j st sm S h ls
    (∀ r ∈ (E.law (A.serve (ideal hash) .start)).support, ¬ r.2.foul) ∧
    (unif (G.Masks × G.veils.Table)).bind (fun w => E.law (A.via (real hash w.1 w.2))) = (E.law (A.serve (ideal hash) .start)).map Prod.fst := by
  intro A
  have no : ∀ r ∈ (E.law (A.serve (ideal hash) .start)).support, ¬ r.2.foul := fun r hr => by
    obtain ⟨s, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact session_fair ls hl fair s z hz
  exact ⟨no, RobustTools.Proof.Table.eq_of_fair (joinedAccounts H f G ok Q R E hash _ A) no⟩

/-- **The premises on the view can be met.** Among four holders with one corrupt, take a statement in which an input and a row share one factor in one ring, so that two products fold
as one, and which has no product in another ring. It keeps all promises. Under a hash with weights 1 and other coins 100, its prover sends three parts on all masks, with `Δ(j) = 0`
in both rings. -/
theorem joined_view_met (a : ZMod 8380417) : setting.Fine ∧ (cube (2 + a) true).count = 1 ∧ (spread (cube (2 + a)) true).products.length = 2 ∧
    ¬ (Log.start : Log setting).Fouls (.prove 1 () (cube (2 + a)) (hands a a)) ∧
    ∀ w, ∃ t : setting.Talk, t.length = 3 ∧ (∀ c, points 1 () (cube (2 + a)) (hands a a) t w 1 c = 0) ∧
      (real (Q := Empty) (R := fun _ => Unit) (fun _ d _ => pure (d, fun _ => (1, 100))) w 0 (.inr (.prove 1 () (cube (2 + a)) (hands a a)))) = pure (some t) := by
  refine ⟨fine, (cube_count _).1, (cube_count _).2, cube_fair a, fun w => ?_⟩
  have k := cube_fair a
  simp only [Log.Fouls, not_or, not_not] at k
  have so := k.2.2.2.2.2.1
  rw [(firstPart _).1] at so
  replace so := (RobustTools.Proof.Account.sound_plus (S := spread (cube (2 + a))) (RobustTools.Proof.Account.atProver setting 1 () w)).2 so
  rw [← (firstPart _).1] at so
  obtain ⟨t, l, e⟩ := talk_sends (Q := Empty) (R := fun _ => Unit) (S := spread (cube (2 + a))) (fun _ => (1, 100)) (fun c ⟨m, hm, k⟩ => k (far hm))
    (fun t => part (cube (2 + a)) t (masked w 1 () (spread (cube (2 + a))) 1 (hands a a 1))) (depth (spread (cube (2 + a))) + 2) () [] (by simp)
  have e' : prove (cube (2 + a)) _ (masked w 1 () (spread (cube (2 + a))) 1 (hands a a 1)) () = pure (some t) := (if_pos so).trans e
  obtain ⟨l', hp, so'⟩ := Account.prove_honest (g := Env.closed.answer) (r := (some t, ())) (s := ()) (by rw [e']; exact mem_lawWith_pure.2 rfl) rfl
  exact ⟨t, by rw [l', cube_depth], joinedTrue _ _ t _ fine.1 k.2.2.1 l' hp so', e'⟩

end RobustTables.Witness.Knitted
