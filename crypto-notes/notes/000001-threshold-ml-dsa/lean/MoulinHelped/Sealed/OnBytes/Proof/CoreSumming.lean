import MoulinHelped.Sealed.OnBytes.Proof.CoreSpoken
import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseFirst
import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseNext
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m n k : ℕ} {i j g : Party G} {v v₀ th prev u : Dig} {t : Task G} {x : Sown G} {H : Hist G} {a b : Phase G} {ts : List ℕ} {msg : Bytes}
  {Y : List Vals} {c : Proc G}
theorem acts_seq {g : Fix G} (p : Act D α) (f : α → Act D β) (b σ) : acts g (p >>= f) b σ = (acts g p b σ).bind fun r => acts g (f r.1.1) r.1.2 r.2 :=
  rights_bind (p.run b) (fun r => (f r.1).run r.2) σ
theorem padAt_eq {g : Fix G} {s : Mid G} (hi : i ∉ G.corrupt) (S) : s.padAt g true i none v S = known g s.keys i v S := by
  unfold Mid.padAt padFrom known
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  by_cases c : j ∈ G.corrupt <;> simp only [Mid.lane, hi, c, false_or, if_true, if_false] <;> rfl
theorem sum_rest {S : Finset (Party G)} (f : Party G → Vals) : (((honest S).erase i).map f).sum = ∑ j ∈ (S \ G.corrupt).erase i, f j := by
  rw [honest, ← List.sum_toFinset _ ((sort_nodup ..).erase _)]
  refine sum_congr (ext fun j => ?_) fun _ _ => rfl
  rw [List.mem_toFinset, (sort_nodup ..).mem_erase_iff, mem_erase, mem_sort]
theorem mem_rest {S : Finset (Party G)} : j ∈ (honest S).erase i ↔ j ∈ (S \ G.corrupt).erase i := by
  rw [honest, (sort_nodup ..).mem_erase_iff, mem_erase, mem_sort]
def sums (D : Form G V) (i : Party G) (a : Proc G) (k : ℕ) (prev v : Dig) (s : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) : Act D (Word G) := do
  let b ← get; let rest := (honest s).erase i
  let none := b.spoke.lookup (v, i) | pure (.summed ((b.spoke.lookup (v, i)).elim 0 (·.2.2.2)))
  let u ← (cell (.string v i) : Calls G _)
  let y ← if ∀ j ∈ rest, (b.spoke.lookup (v, j)).isSome then do
      let all ← List.sum <$> (honest s).mapM fun j => let z := (b.spoke.lookup (v, j)).getD (a, k, prev, 0); feeding j z.1 z.2.1 z.2.2.1
      let left := all - (rest.map fun j => (b.spoke.lookup (v, j)).elim 0 (·.2.2.2)).sum
      let y := leaves s n own i fun c => ((left c).1, if own ∧ ∃ j ∈ rest, Owns s n j c then (nth u c).2 else (left c).2)
      modify fun b => { b with gap := (v, left - y) :: b.gap }
      pure y
    else pure (leaves s n own i (nth u))
  modify fun b => { b with spoke := ((v, i), a, k, prev, y) :: b.spoke }
  pure (.summed y)
theorem summing_eq {run : Phase G} {κ f y} (e : c.memory.phases (k + 1) = some run) (wt : run.wait = some κ) (hd : run.log.head? = some (f, y)) :
    (summing i c k prev : Act D _) = sums D i c k prev (c.phase k).2 c.t.signers (sizeOf c.t (attemptsOf run) f.step) (f.step matches .accept _) := by
  simp only [summing, e, wt, hd]; rfl
namespace Both
/-- What the step of i on v leaves of the relation w. -/
structure Carried (w w' : Both D) (i : Party G) (v v₀ : Dig) : Prop where
  (g : w'.g = w.g) (S : w'.S = w.S) (desk : w'.B.desk = w.B.desk) (log : w'.B.log = w.B.log) (seen : w'.s.seen = w.s.seen) (keys : w'.s.keys = w.s.keys)
  procs : ∀ j a a', w.ProcOk j a a' → w'.ProcOk j a a'
  began : ∀ j f u t x th H a ts m, w'.Began j f u t x th H a ts m → w.Began j f u t x th H a ts m
  opened : ∀ f u, u ≠ v → w'.Opened f u i → w.Opened f u i ∧ w'.opened (u, i) = w.opened (u, i)
  told : ∀ u, u ≠ v → (w'.B.spoke.lookup (u, i)).isSome → (w.B.spoke.lookup (u, i)).isSome ∧ w'.told (u, i) = w.told (u, i)
  (here : (w'.B.spoke.lookup (v, i)).isSome) (start : w'.Opened true v₀ i)
/-- All records on v have the size and the kind of this round. -/
theorem Inv.sent (h : w.Inv m) (A : Apart w.s.seen) (sp : w.Speaks i v v₀ t x th H a ts msg Y b c k prev n) {f} (e : w.B.spoke.lookup (v, j) = some f) :
    f.2.2.2 = leaves t.signers (sizeOf t ts (stepOf b)) (ownOf b) j (w.first v j).2 ∧ w.Opened true v₀ j ∧
      (j = i → (w.first v j).1 = bodyAt b + known w.g w.K i v t.signers) := by
  obtain ⟨v₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, bg₁, o, sm₁, q₁, r₁, r₂, r₃, -⟩ := h.pads.record v j f e
  obtain ⟨rfl, rfl, -, rfl, rfl, rfl, rfl, -, e₉⟩ := agree A sp.began sp.summed bg₁ sm₁
  have := h.serves A sp.began sp.summed sp.quick sp.ne (fun y Y' e => ⟨_, _, _, (sp.before y Y' e).1⟩) _ r₃ rfl
  simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
  refine ⟨by rw [r₂, this.1, ← this.2], o, fun e => ?_⟩
  obtain ⟨-, -, rfl⟩ := e₉ e
  cases q₁.symm.trans sp.quick
  exact e ▸ r₁
theorem Inv.summing (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (A : Apart w.s.seen) (sp : w.Speaks i v v₀ t x th H a ts msg Y b c k prev n)
    (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid) (d l) :
    let out := w.s.paddedAt w.g true i v t.signers (sizeOf t ts (stepOf b)) (ownOf b) (bodyAt b)
    ∀ r ∈ (acts w.g (summing i c k prev) (shell w.B d l) (w.z, w.u)).support, r.1.1 = .summed out.1 ∧ ∃ w' : Both D, w'.s = out.2 ∧ r.1.2 = shell w'.B d l ∧
      r.2 = (w'.z, w'.u) ∧ w'.Inv m ∧ w.Carried w' i v v₀ := by
  intro out r mr
  obtain ⟨b', hb, lk, -⟩ := sp.run
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief sp.quick
  have hi := sp.began.signer
  obtain ⟨y₀, hd⟩ : ∃ y₀, b'.log.head? = some (f₀, y₀) := by
    have := lk.head; rw [B₀.head] at this
    obtain ⟨⟨f₁, y₁⟩, e₁, e₂⟩ := Option.map_eq_some_iff.1 this
    cases e₂; exact ⟨_, e₁⟩
  have st : stepOf b = f₀.step := by simp only [stepOf, B₀.head, Option.elim_some]
  have pad := padAt_eq (g := w.g) (s := w.s) (v := v) (mem_sdiff.1 hi).2 t.signers
  rw [summing_eq (Option.mem_def.1 hb) (lk.wait.trans B₀.wait) hd, sp.phase, sp.task, att_like lk, B₀.attempts sp.ne, ← st] at mr
  change r ∈ (acts w.g (sums D i c k prev v t.signers (sizeOf t ts (stepOf b)) (ownOf b)) _ _).support at mr
  rw [sums, acts_then _ (acts_get ..)] at mr
  cases e : w.B.spoke.lookup (v, i) with
  | some f =>
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 ((h.pads.spoke (v, i)).2 (by rw [e]; rfl))
    obtain ⟨s₁, s₂, s₃⟩ := h.sent A sp e
    have fz : w.first v i = z := by rw [first, ez]; rfl
    simp only [e] at mr
    cases (PMF.mem_support_pure_iff ..).1 mr
    have eo : out = (f.2.2.2, { w.s with uses := (v, .inr (t.signers, sizeOf t ts (stepOf b), ownOf b)) :: w.s.uses }) := by
      simp only [out, Mid.paddedAt, ez, pad, if_true, s₁, ← fz, s₃ rfl, sub_self, add_zero]
    obtain ⟨st, sl, rc, tg, ph, rn, pd, pr⟩ := h.mono (Nat.le_succ m)
    refine ⟨by rw [eo]; rfl, { w with s := out.2 }, rfl, rfl, rfl, ?_, ?_⟩ <;> rw [eo]
    · refine ⟨{ st with }, { sl with }, { rc with }, { tg with }, { ph with }, { rn with }, { pd with record := fun u j f e => ?_, uses := fun y my => ?_ }, pr⟩
      · obtain ⟨v₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, bg₁, o, sm₁, q₁, r₁, r₂, r₃, r₄⟩ := pd.record u j f e
        exact ⟨v₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, bg₁, o, sm₁, q₁, r₁, r₂, .tail _ r₃, r₄⟩
      · rcases List.mem_cons.1 my with rfl | my
        swap; · exact pd.uses y my
        obtain ⟨v₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, bg₁, o, sm₁, q₁, r₁, r₂, r₃, r₄⟩ := pd.record v i f e
        have := h.serves A sp.began sp.summed sp.quick sp.ne (fun y Y' e => ⟨_, _, _, (sp.before y Y' e).1⟩) _ r₃ rfl
        have u := pd.uses _ r₃
        dsimp only at this u ⊢
        rwa [this] at u
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ u => u, fun _ _ _ _ _ _ _ _ _ _ u => u, fun _ _ _ u => ⟨u, rfl⟩, fun _ _ u => ⟨u, rfl⟩, congrArg Option.isSome e, s₂⟩
  | none =>
    have new' : w.s.spoke.lookup (v, i) = none := by
      rw [← Option.not_isSome_iff_eq_none, h.pads.spoke, e]; exact Bool.false_ne_true
    let μ := bodyAt b + known w.g w.K i v t.signers
    let ω := w.s.stringAt w.g true i v t.signers (sizeOf t ts (stepOf b)) (ownOf b) μ
    let y := leaves t.signers (sizeOf t ts (stepOf b)) (ownOf b) i ω
    let w₁ := w.spoken i v (c, k, prev, y) μ ω (t.signers, sizeOf t ts (stepOf b), ownOf b) n
    have eo : out = (y, w₁.s) := by simp only [out, Mid.paddedAt, new', pad]; rfl
    have P : w₁.Pre v (m + 1) := h.spoken A sp e ω
    have at₁ : w₁.B.spoke.lookup (v, i) = some (c, k, prev, y) := lookup_at
    have car : w.Carried w₁ i v v₀ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ u => u.spoken, fun _ _ _ _ _ _ _ _ _ _ u => u, fun f u d o => ⟨by
        cases f
        exacts [o, (congrArg Option.isSome (spoken_B fun e => d (Prod.mk.inj e).1)).symm.trans o], by
        simp only [w₁, Both.spoken]; split
        exacts [update_of_ne (fun e => d (Prod.mk.inj e).1) .., rfl]⟩,
      fun u d o => ⟨(congrArg Option.isSome (spoken_B fun e => d (Prod.mk.inj e).1)).symm.trans o, update_of_ne (fun e => d (Prod.mk.inj e).1) ..⟩,
      congrArg Option.isSome at₁, let ⟨_, _, _, _, _, _, _, _, _, _, bg, o, sm, _⟩ := P.record v i _ at₁; (agree (w := w) A sp.began sp.summed bg sm).1 ▸ o⟩
    have iff : (∀ j ∈ (honest t.signers).erase i, (w.B.spoke.lookup (v, j)).isSome) ↔ w.s.Closed v (t.signers.erase i) := by
      refine forall_congr' fun j => imp_congr ?_ (h.pads.spoke _).symm
      rw [mem_rest]; simp only [mem_erase, mem_sdiff, and_assoc]
    simp only [e] at mr
    rw [acts_then _ (acts_lift _ (rights_cell ..))] at mr
    by_cases cl : w.s.Closed v (t.signers.erase i)
    swap
    · rw [if_neg (iff.not.2 cl)] at mr
      cases (PMF.mem_support_pure_iff ..).1 mr
      have eω : ω = nth (w.g (.inl (.string v i))) := by funext c; simp only [ω, Mid.stringAt, if_true, if_neg cl]
      refine ⟨by rw [eo]; simp only [y, eω], w₁, by rw [eo], by simp only [w₁, y, eω]; rfl, rfl, (P.inv A sp.began sp.summed fun u => cl fun j hj => ?_).mono (Nat.le_succ m), car⟩
      obtain ⟨⟨n₁, n₂⟩, n₃⟩ : (j ≠ i ∧ j ∈ t.signers) ∧ j ∉ G.corrupt := by simpa using hj
      exact (congrArg Option.isSome (spoken_s fun e => n₁ (Prod.mk.inj e).2)).symm.trans (u j (mem_sdiff.2 ⟨n₂, n₃⟩))
    have fi : w₁.first v i = (μ, ω) := congrArg (Option.getD · 0) lookup_at
    have fo (j) (hj : j ∈ (t.signers \ G.corrupt).erase i) : w₁.first v j = w.first v j := spoken_first fun e => (mem_erase.1 hj).1 (Prod.mk.inj e).2
    have old (j) (hj : j ∈ (t.signers \ G.corrupt).erase i) : ∃ f, w.B.spoke.lookup (v, j) = some f := Option.isSome_iff_exists.1 (iff.2 cl j (mem_rest.2 hj))
    have owed : w.s.owed v t.signers i = ∑ j ∈ (t.signers \ G.corrupt).erase i, ((w₁.first v j).1 - (w₁.first v j).2) := sum_congr rfl fun j hj => by
      obtain ⟨f, e⟩ := old j hj
      obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 ((h.pads.spoke (v, j)).2 (by rw [e]; rfl))
      rw [fo j hj, first, ez]; rfl
    have eω : (w₁.first v i).2 = fun c => ((((w₁.first v i).1 + ∑ j ∈ (t.signers \ G.corrupt).erase i, ((w₁.first v j).1 - (w₁.first v j).2) : Vals) c).1,
        if ownOf b ∧ ∃ j ∈ (t.signers \ G.corrupt).erase i, Owns t.signers (sizeOf t ts (stepOf b)) j c then (nth (w.g (.inl (.string v i))) c).2
        else (((w₁.first v i).1 + ∑ j ∈ (t.signers \ G.corrupt).erase i, ((w₁.first v j).1 - (w₁.first v j).2) : Vals) c).2) := by
      rw [fi, ← owed]; funext c; simp only [ω, Mid.stringAt, if_true, if_pos cl]
    have C : w₁.Closing i g v v₀ t x th H a ts msg Y b := ⟨sp.began, sp.summed, sp.quick, car.here, fun j hj => by
        by_cases d : j = i
        · rw [d]; exact congrArg Option.isSome lookup_at
        · exact (congrArg Option.isSome (spoken_s fun e => d (Prod.mk.inj e).2)).trans (cl j (by simpa [d] using hj)), hg, ln,
      fun π z => gap_low sdiff_subset hi (fun j => (w₁.first v j).1) π (fun j => (w₁.first v j).2) z _ eω⟩
    have F : w₁.Feeds v t (sizeOf t ts (stepOf b)) (ownOf b) m := by
      rcases Y with _ | ⟨y, Y⟩
      exacts [feeds_first hG sd P A C, feeds_next hG sd P A C]
    rw [if_pos (iff.2 cl), map_eq_pure_bind, LawfulMonad.bind_assoc, acts_seq] at mr
    obtain ⟨q, mq, mr⟩ := (PMF.mem_support_bind_iff ..).1 mr
    obtain ⟨π, bs, ps, wt, pd, fedY, z, e₁, e₂, e₃, I, up⟩ := F (shell w.B d l) (fun j => (w.B.spoke.lookup (v, j)).getD (c, k, prev, 0)) rfl rfl rfl rfl rfl rfl (fun j hj => by
      by_cases d : j = i
      · subst d; exact ⟨_, at₁, by simp only [e, Option.getD_none, and_self]⟩
      · obtain ⟨f, e⟩ := old j (mem_erase.2 ⟨d, hj⟩)
        exact ⟨f, (spoken_B fun e => d (Prod.mk.inj e).2).trans e, by simp only [e, Option.getD_some, and_self]⟩) q mq
    have rest : (((honest t.signers).erase i).map fun j => (w.B.spoke.lookup (v, j)).elim 0 (·.2.2.2)).sum =
        ∑ j ∈ (t.signers \ G.corrupt).erase i, leaves t.signers (sizeOf t ts (stepOf b)) (ownOf b) j (w₁.first v j).2 := by
      rw [sum_rest]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨f, e⟩ := old j hj
      rw [e, fo j hj]; exact (h.sent A sp e).1
    have ey := closing_eq (n := sizeOf t ts (stepOf b)) (own := ownOf b) sdiff_subset hi (fun j => (w₁.first v j).1) π (fun j => (w₁.first v j).2) z (nth (w.g (.inl (.string v i))))
    dsimp only at ey
    rw [← eω, fi] at ey
    cases (PMF.mem_support_pure_iff ..).1 mr
    simp only [mem_rest, e₁, rest, e₂]
    have ey' : (leaves t.signers (sizeOf t ts (stepOf b)) (ownOf b) i fun c => _) = y := ey
    refine ⟨by rw [eo]; exact congrArg _ ey', w₁.moved v _ bs ps wt pd q.2.1 fedY, by rw [eo]; rfl, ?_, Prod.ext rfl e₃, I, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j a a' u => up j a a' u.spoken, car.began,
      car.opened, car.told, car.here, car.start⟩⟩
    have gap : ∑ j ∈ t.signers \ G.corrupt, leaves t.signers (sizeOf t ts (stepOf b)) (ownOf b) j ((w₁.first v j).1 + π j) -
        ∑ j ∈ (t.signers \ G.corrupt).erase i, leaves t.signers (sizeOf t ts (stepOf b)) (ownOf b) j (w₁.first v j).2 - y =
        ∑ j ∈ t.signers \ G.corrupt, (leaves t.signers (sizeOf t ts (stepOf b)) (ownOf b) j ((w₁.first v j).1 + π j) -
          leaves t.signers (sizeOf t ts (stepOf b)) (ownOf b) j (w₁.first v j).2) := by
      rw [sum_sub_distrib, ← sum_erase_add _ _ hi, ← sum_erase_add (t.signers \ G.corrupt) (fun j => leaves _ _ _ j (w₁.first v j).2) hi, fi, sub_sub]
    rw [← gap]
    erw [ey']
    rfl
end Both
end MoulinHelped.Sealed.OnBytes.Core
