import Sylvanite.Proof.Impl.Tokens.DeskRefineKitRest
import Sylvanite.Proof.Impl.Tokens.DeskRealCode
/-! Setting up, making objects, the passing of time, and looking. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ} {N : ℕ} {w : Hall Λ} {a : ℕ → Whole} {σ : Ind.Notes} {σ' : Counts} {c c' : Bl S Z.X}
  {s : Ideal Λ} {zs : ℕ → Note}

theorem tied_look (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) (n) : Tied Z (.look n) N (w, (a, σ), c) ((s, σ', zs), c') := by
  unfold Tied Ctx.left Ctx.right stack
  simp only [hall, ideal]
  erw [Ind.flat_map, under_whole]
  refine .pure ⟨?_, K⟩
  dsimp only
  rcases e : (w.users n).cfg with _ | ⟨x, lead⟩
  · exact (K.bare n e).2.2.symm
  · exact (K.client n x lead e).2.2.2.symm

theorem Knit.isSome (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) (n) : (s.clients n).isSome = (w.users n).cfg.isSome := by
  rcases e : (w.users n).cfg with _ | ⟨x, lead⟩
  · exact congrArg Option.isSome (K.bare n e).2.2
  · exact congrArg Option.isSome (K.client n x lead e).2.2.2

theorem tied_make (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) (n h op site) :
    Tied Z (.make n h op site) N (w, (a, σ), c) ((s, σ', zs), c') := by
  have e : s.jobs h = none ↔ w.clerks h = none := by
    refine ⟨fun x => ?_, fun x => (K.free h x).1⟩
    rcases y : w.clerks h with _ | cl
    · rfl
    · obtain ⟨j, _, _, p, -⟩ := K.tab h cl y; cases x.symm.trans p
  unfold Tied Ctx.left Ctx.right stack
  simp only [hall, ideal, K.isSome, e]
  split
  swap; · exact .pure ⟨rfl, K⟩
  rename_i g
  obtain ⟨f₁, f₂, f₃⟩ := K.free h g.1
  refine .pure ⟨rfl, { K.glob with }, K.bare, K.client, fun i p => ?_, fun i cl p => ?_, fun i i' j j' p p' o x x' => ?_⟩
  · have ne : i ≠ h := by rintro rfl; simp [Hall.set] at p
    simp only [Hall.set, Function.update_of_ne ne] at p ⊢
    exact K.free i p
  · by_cases ne : i = h
    · subst ne
      simp only [Hall.set, Function.update_self, Option.some.injEq] at p ⊢
      subst p
      obtain ⟨⟨x, lead⟩, q⟩ := Option.isSome_iff_exists.1 g.2.1
      exact ⟨_, x, lead, rfl, q, ⟨rfl, rfl, rfl, g.2.2, rfl⟩, rfl, by simp, ⟨fun _ y => (y rfl).elim, fun _ => rfl⟩,
        fun _ => by simpa using fun t ht => congrArg (·.shown) (f₃ n t ht), fun _ => ⟨rfl, fun _ => ⟨rfl, f₂, f₃ n⟩⟩, fun y => (y rfl).elim⟩
    · simp only [Hall.set, Function.update_of_ne ne] at p ⊢
      exact K.tab i cl p
  · have old {i j} (p : Function.update s.jobs h (some { owner := n, op, site }) i = some j) (x : Holding j) : s.jobs i = some j := by
      by_cases ne : i = h
      · subst ne; rw [Function.update_self] at p; cases p; exact absurd x.1 (show ¬ Phase.unbar.ctorIdx ≤ Phase.idle.ctorIdx by decide)
      · rwa [Function.update_of_ne ne] at p
    exact K.one i i' j j' (old p x) (old p' x') o x x'

theorem pass_time (F : Feed Λ) (z p) (b : p.1 < 2 ^ 62) : p.1 ≤ (F.pass z p).1 ∧ (F.pass z p).1 < 2 ^ 62 := by
  cases z <;> simp only [Feed.pass, Sum.elim_inl, Sum.elim_inr]
  · split
    · dsimp only; omega
    · omega
  · exact ⟨le_rfl, b⟩

theorem reached_lists {F : Feed Λ} {p} (r : F.Reached p) : Λ.Reached p.2 := by
  induction r with
  | init => exact .init
  | next x _ ih =>
    cases x <;> simp only [Feed.pass, Sum.elim_inl, Sum.elim_inr]
    · split
      · cases F.tick; exacts [ih, ih.next ..]
      · exact ih
    · exact ih.next ..

theorem pass_read {p} (r : Z.F.Reached p) (z d n) (x : Λ.Read p.2 d n) : Λ.Read (Z.F.pass z p).2 d n := by
  have k := (Z.sound.1 _ (reached_lists r)).2
  cases z <;> simp only [Feed.pass, Sum.elim_inl, Sum.elim_inr]
  · split
    · cases Z.F.tick; exacts [x, (k _ _).1 _ _ x]
    · exact x
  · exact (k _ _).1 _ _ x

theorem tied_ask (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) (z) : Tied Z (.ask z) N (w, (a, σ), c) ((s, σ', zs), c') := by
  obtain ⟨n₁, n₂, n₃, n₄⟩ := K.glob.now
  dsimp only at n₁ n₂ n₃ n₄
  obtain ⟨le, lt⟩ := pass_time Z.F z w.now n₃
  have u : Ind.flat Z.under (call (RG := Obs.Ans leakage) (.ask (Z.F.pass z w.now).1)) ((a, σ), c) =
      pure ((), (a, { σ with time := max σ.time (Z.F.pass z w.now).1 }), c) := rfl
  unfold Tied Ctx.left Ctx.right stack
  simp only [hall, ideal, n₁]
  erw [Ind.flat_map, u]
  refine .pure ⟨congrArg (_, ·) K.glob.keys.1.symm, ⟨⟨rfl, by simp [n₂, le], lt, n₄.next z⟩, K.glob.keys, K.glob.counts, K.glob.chosen, K.glob.core,
    fun m ref p => ?_, K.glob.newest⟩, fun n p => ?_, fun n x lead p => ?_, K.free, fun h cl p => ?_,
    fun h h' j j' p p' o x x' y y' => K.one h h' j j' p p' o x x' (le.trans y) (le.trans y')⟩
  · obtain ⟨n, p, q, d, u, e, t, r, v⟩ := K.glob.selects m ref p
    exact ⟨n, p, q.trans (era_le le), d, u, e, t, pass_read n₄ z _ _ r, v⟩
  · obtain ⟨x, y, v⟩ := K.bare n p
    exact ⟨x, y, congrArg (Option.map _) v⟩
  · obtain ⟨q, r, t, v⟩ := K.client n x lead p
    refine ⟨q, r, t.later le, (congrArg (Option.map _) v).trans ?_⟩
    exact congrArg (fun m => some (x, m)) (t.mem_later le _)
  · obtain ⟨j, x, lead, q, r, t⟩ := K.tab h cl p
    exact ⟨j, x, lead, q, r, t.later (by omega) le⟩

theorem settings {x : accept.Config} {lead n} (f : Fits Z.l Z.D Z.P Z.ok n x lead) (ad : (admitted Z.code Z.k x).isSome)
    (r : val (desk.roomy x) = some true) : Settings Z x lead := by
  obtain ⟨p, q, v⟩ := Visits.admitted_cfg ad
  obtain ⟨y, e, hy⟩ := Un.val_of_spec (roomy_spec x)
  have hy := hy.1 (Option.some.inj (e.symm.trans r))
  have k : ∃ κ, completed x = { x with kind := κ } := by
    unfold completed; cases (val (kind.kind x.kind.value)).join; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  obtain ⟨κ, k⟩ := k
  have pe := f.2.2.2.2.2
  refine ⟨p, q, ⟨by rw [k]; exact pe, by omega⟩, by rw [k]; exact Z.sound.2.2.2.2 x f.2.2.1, ⟨by rw [k]; simp [cfgV], ?_⟩, f.2.2.2.2.1, f.2.2.2.1⟩
  rw [k]; change _ ≤ x.failures.val; omega

theorem tied_setup (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) (n x lead) :
    Tied Z (.setup n x lead) N (w, (a, σ), c) ((s, σ', zs), c') := by
  obtain ⟨u₁, u₂, u₃⟩ := K.glob.counts
  dsimp only at u₁ u₂ u₃
  have no : s.clients n = none ↔ (w.users n).cfg = none := by
    rw [← Option.not_isSome_iff_eq_none, K.isSome, Option.not_isSome_iff_eq_none]
  have fi : Fits Z.l Z.D Z.P Z.ok w.count x lead ↔ lead.val ≤ Z.D ∧ Fits Z.l Z.D Z.P Z.ok w.count x 0 := by
    unfold Fits; simp only [Nat.zero_le, true_and]; tauto
  have nay (v : ¬ (Fits Z.l Z.D Z.P Z.ok w.count x 0 ∧ (admitted Z.code Z.k x).isSome ∧
      val (desk.roomy x) = some true)) : Z.sim.admits x (σ', zs) = (false, σ', zs) := if_neg (u₂ ▸ v)
  have yea (v : Fits Z.l Z.D Z.P Z.ok w.count x 0 ∧ (admitted Z.code Z.k x).isSome ∧
      val (desk.roomy x) = some true) :
      Z.sim.admits x (σ', zs) = (true, { σ' with users := σ'.users + 1 }, zs) := if_pos (u₂ ▸ v)
  unfold Tied Ctx.left Ctx.right stack
  simp only [hall, ideal, no]
  by_cases g : (w.users n).cfg = none ∧ Fits Z.l Z.D Z.P Z.ok w.count x lead ∧ val (desk.roomy x) = some true
  swap
  · rw [if_neg g]
    split
    · rename_i y
      erw [nay fun v => g ⟨y.1, fi.2 ⟨y.2, v.1⟩, v.2.2⟩]
      exact .pure ⟨rfl, K⟩
    · exact .pure ⟨rfl, K⟩
  obtain ⟨b₁, b₂, b₃⟩ := K.bare n g.1
  dsimp only at b₁ b₂ b₃
  rw [if_pos g, if_pos ⟨g.1, (fi.1 g.2.1).1⟩]
  erw [Ind.flat_map, under_send]
  simp only [Ctx.one, simulate]
  have al : Allowed Z.l (fun _ => True) σ.users x := ⟨u₁ ▸ g.2.1.1, g.2.1.2.1, trivial⟩
  by_cases ad : (admitted Z.code Z.k x).isSome
  swap
  · rw [if_neg fun v => ad v.2.2]
    erw [nay fun v => ad v.2.1]
    have : Knit Z N (w, (Function.update a n (a n), σ), c) ((s, σ', zs), c') := by rwa [Function.update_eq_self]
    exact .pure ⟨rfl, this⟩
  rw [if_pos ⟨by rw [b₂], al, ad⟩]
  erw [yea ⟨(fi.1 g.2.1).2, ad, g.2.2⟩]
  have st := settings g.2.1 ad g.2.2
  suffices Knit Z N ({ w with users := Function.update w.users n { cfg := some (x, lead) }, count := w.count + 1 },
      (Function.update a n { a n with cfg := some (x, lead), no := σ.users }, { σ with users := σ.users + 1 }), c)
      (({ s with clients := Function.update s.clients n (some (x, { lead })) }, { σ' with users := σ'.users + 1 }, zs), c') from
    .pure ⟨rfl, this⟩
  refine ⟨⟨K.glob.now, K.glob.keys, ⟨congrArg (· + 1) u₁, congrArg (· + 1) u₂, u₃⟩, K.glob.chosen, K.glob.core, K.glob.selects, K.glob.newest⟩,
    fun i p => ?_, fun i y ld p => ?_, fun h p => ?_, fun h cl p => ?_, K.one⟩
  · have ne : i ≠ n := by rintro rfl; simp at p
    simp only [Function.update_of_ne ne] at p ⊢
    exact K.bare i p
  · by_cases ne : i = n
    · subst ne
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at p ⊢
      obtain ⟨rfl, rfl⟩ := p
      rw [b₂]
      refine ⟨⟨rfl, rfl⟩, st, ⟨by simp [times, Rec.readTimes], by simp [times, counted, Rec.readTimes], by simp, by simp, by simp, by simp, by simp⟩, rfl, ?_⟩
      simp only [Shelf.mem, Mem.mk.injEq]
      exact ⟨trivial, funext fun _ => by simp [Rec.readTimes], by simp, rfl, by rw [Nat.sub_eq_zero_of_le (by omega)]; rfl⟩
    · simp only [Function.update_of_ne ne] at p ⊢
      exact K.client i y ld p
  · obtain ⟨f₁, f₂, f₃⟩ := K.free h p
    refine ⟨f₁, f₂, fun i t ht => ?_⟩
    by_cases ne : i = n
    · subst ne; simp only [Function.update_self]; exact f₃ i t ht
    · simp only [Function.update_of_ne ne]; exact f₃ i t ht
  · obtain ⟨j, y, ld, q, r, t⟩ := K.tab h cl p
    have ne : cl.owner ≠ n := by intro e; rw [e] at r; cases g.1.symm.trans r
    simp only [Function.update_of_ne ne]
    exact ⟨j, y, ld, q, r, t⟩

theorem others : Others := by
  rintro _ _ _ _ _ _ _ _ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ K
  exact ⟨tied_setup K, tied_make K, tied_ask K, tied_look K⟩

end Sylvanite.Tok.Desk
