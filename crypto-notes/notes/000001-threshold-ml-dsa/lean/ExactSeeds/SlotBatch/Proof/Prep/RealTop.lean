import ExactSeeds.SlotBatch.Proof.Prep.RealJudge
/-! # The functionality of the engine realizes the preparation -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Sim
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Dealing B} {K : Link G Δ} {X : G.Profile} {L : Reading G N} {A : Mat}
  {M : G.Program → G.Matching} {t : St K}
theorem bare_going {s : G.Func} {i n rid r} : (bare s).stand i n = .going rid r ↔ s.stand i n = .going rid r := by
  simp only [bare]; cases s.stand i n <;> simp
theorem bare_joined {R : G.Record} : ({ R with car := 0, las := 0, priv := fun j => blank (R.priv j) } : G.Record).Joined ↔ R.Joined := by
  simp [Setting.Record.Joined, blank]
/-- A call on a name that all have joined. -/
theorem fits_paged (g : Given X M K L A) (h : Good X L A t) {c : G.Adv} (hc : Plays c) {rid R} (hR : t.s.records rid = some R)
    (j : R.Joined) (ab : about (bare t.s) c = some rid) : Fits X L A M t c ((t.book rid).elim (sample (opens K L A (bare t.s) rid
      { R with car := 0, las := 0, priv := fun j => blank (R.priv j) })) pure >>= paged K L A M (bare t.s) c t.book rid) := by
  have main {t' : St K} {y} (a : At X L A t' t.book (bare t.s) rid y R) (s : Settled L A t'.s rid y) (e : t'.s = t.s) :
      Fits X L A M t' c (paged K L A M (bare t.s) c t.book rid y) := by
    cases c
    all_goals first | exact hc.elim | skip
    case spoil n => obtain rfl := Option.some.inj ab; exact fits_spoil g a s
    all_goals rw [paged, if_neg (fun z => nomatch z.1), pure_bind]
    case name n e => obtain rfl := Option.some.inj ab; exact fits_name g a s e
    case «show» n e => obtain rfl := Option.some.inj ab; exact fits_show g a s e
    all_goals
      simp only [about] at ab
      split at ab
      swap
      · cases ab
      rename_i q
      obtain rfl := Option.some.inj ab
    · exact fits_enter g a s _ _ (e ▸ bare_going.1 q) q (e ▸ rfl)
    · exact fits_judge g a s _ (e ▸ bare_going.1 q) q fun d => by simp [bare, e]
  cases hb : t.book rid with
  | some y =>
    exact main ⟨h.1, fun n z _ => h.2 n z not_false, by rw [← hb, update_eq_self], hR, rfl⟩ (h.2 rid y not_false hb) rfl
  | none =>
    intro F F' hF T
    obtain ⟨e, ok⟩ := step_open g h.1 hb hR j fun s => mean (lawWith G.oracle.answer (adversary M c s) T) fun r => F (r.1.1, r.1.2, r.2)
    rw [e, Option.elim, mean_lawWith_sample_seq]
    exact mean_congr _ fun y hy => main (t' := t.set rid y) ⟨(ok y hy).1, rests_set h.2 rfl (note_self hR).symm, rfl, hR, rfl⟩
      (ok y hy).2 rfl F F' hF T
/-- A call that changes no page. -/
theorem fits_idle (h : Good X L A t) {c : G.Adv} {a : Adv.Ans G c} {s s' : G.Func} (mv : Moves X L A t s)
    (real : ∀ hid, adversary M c (t.dress hid) = pure (a, (t.side s).dress hid))
    (sim : adversary M c (mix (bare t.s) t.book) = pure (a, s'))
    (v : ∀ (k : Unit → Acts (G := G) Δ (Adv.Ans G c × (G.Dg → Option (Page K)))) T φ,
      mean (lawWith (below' M L A Δ) (verdict Δ (bare t.s) c s' (pure ()) >>= k) ((t.s, t.v), T)) φ =
      mean (lawWith (below' M L A Δ) (k ()) ((s, t.v), T)) φ) : Fits X L A M t c
      (play K M (bare t.s) c t.book >>= fun r => verdict Δ (bare t.s) c r.2 (pure ()) >>= fun _ => pure (r.1, t.book)) :=
  fun F F' hF T => by
  rw [play_pure sim, pure_bind, v, mean_lawWith_pure]
  refine Eq.trans ?_ (hF a (t.side s) T ⟨mv.1, mv.2.2.1 _ h.2⟩)
  exact mean_congr' mv.2.1 fun hid _ => by rw [real, mean_lawWith_pure]
theorem fits_body (g : Given X M K L A) (h : Good X L A t) {c : G.Adv} (hc : Plays c) :
    Fits X L A M t c (body K L A M (bare t.s) c t.book) := by
  unfold body
  split
  swap
  next rid R₀ e =>
    obtain ⟨n, ab, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨R₁, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 a
    split_ifs at e with j
    cases e
    exact fits_paged g h hc hR (bare_joined.1 j) ab
  next e =>
    have i := h.1
    have stay : Moves X L A t t.s := i.keep rfl rfl (fun _ _ => rfl) (fun _ _ a => .inl a) i.salt i.made i.store i.joining i.going i.went
    have shut {rid} (ab : about (bare t.s) c = some rid) : t.book rid = none ∧ ∀ R, t.s.records rid = some R → ¬ R.Joined := by
      have n (R) (hR : t.s.records rid = some R) : ¬ R.Joined := fun j => by
        rw [ab, Option.bind_some, show (bare t.s).records rid = (t.s.records rid).map _ from rfl, hR, Option.map_some, Option.bind_some,
          if_pos (bare_joined.2 j)] at e
        cases e
      refine ⟨by_contra fun b => ?_, n⟩
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 b
      obtain ⟨R, hR⟩ := i.booked rid y hy
      exact n R hR ((i.record rid R hR).page y hy).joined
    have both {rid} (ab : about (bare t.s) c = some rid) : (∀ hid R, (t.dress hid).records rid = some R → ¬ R.Joined) ∧
        ∀ R, (mix (bare t.s) t.book).records rid = some R → ¬ R.Joined := by
      refine ⟨fun hid R a => (shut ab).2 R (dress_none (shut ab).1 hid ▸ a), fun R a => ?_⟩
      simp only [mix, (shut ab).1, Option.elim] at a
      obtain ⟨R', hR, rfl⟩ := Option.map_eq_some_iff.1 a
      exact fun j => (shut ab).2 R' hR (bare_joined.1 j)
    have idle {i' n} (ab : about (bare t.s) c = match (bare t.s).stand i' n with | .going rid _ => some rid | _ => none) (rid r) :
        t.s.stand i' n ≠ .going rid r := fun q => by
      obtain ⟨-, R, hR, j⟩ := i.going _ _ _ _ q
      exact (shut (by rw [ab, bare_going.2 q])).2 R hR j
    cases c
    all_goals first | exact hc.elim | skip
    case name rid e' =>
      refine fits_idle h stay (a := ()) (s' := mix (bare t.s) t.book) (fun hid => ?_) ?_ fun _ _ _ => rfl
      all_goals
        simp only [adversary]
        split
        next q => first | rw [if_neg fun z => (both rfl).1 _ _ q z.1]; rfl | rw [if_neg fun z => (both rfl).2 _ q z.1]
        rfl
    case «show» rid e' =>
      refine fits_idle h stay (a := 0) (s' := mix (bare t.s) t.book) (fun hid => ?_) ?_ fun _ _ _ => rfl
      all_goals
        refine congrArg (fun a => pure (a, _)) (funext fun p => ?_)
        split
        next q => first | exact dif_neg fun z => (both rfl).1 _ _ q z.1 | exact dif_neg fun z => (both rfl).2 _ q z.1
        rfl
    case spoil rid =>
      refine fits_idle h stay (a := none) (s' := mix (bare t.s) t.book) (fun hid => ?_) ?_ fun _ _ _ => rfl
      all_goals
        simp only [adversary]
        split
        next q => first | rw [if_neg fun z => (both rfl).1 _ _ q z.2.1]; rfl | rw [if_neg fun z => (both rfl).2 _ q z.2.1]
        rfl
    case enter j n e' off =>
      refine fits_idle h stay (a := 0) (s' := mix (bare t.s) t.book) (fun hid => ?_) ?_ fun k _ _ => by
        rw [verdict, if_pos (show (mix _ _).stand j n = (bare t.s).stand j n from rfl), pure_bind]
      all_goals
        simp only [adversary]
        split
        next q _ => first | exact (idle rfl _ _ q).elim | exact (idle rfl _ _ (bare_going.1 q)).elim
        rfl
    case judge j n o =>
      cases q : t.s.stand j n
      case going => exact (idle rfl _ _ q).elim
      case joined rid =>
        have q' : (mix (bare t.s) t.book).stand j n = .joined rid := by simp only [mix, bare, q]
        refine fits_idle h (i.over j n) (a := ()) (s' := { mix (bare t.s) t.book with stand := Setting.put (bare t.s).stand j n .over })
          (fun hid => ?_) (by simp only [adversary, q']; rfl) fun k _ _ => ?_
        · simp only [adversary, show (t.dress hid).stand j n = .joined rid from q]; rfl
        · simp only [verdict, Setting.put, update_self]
          rw [mean_call_pure (a := ((), { t.s with stand := Setting.put t.s.stand j n .over }, t.v)) _ _ _ (by simp only [preparing, q])]
          rfl
      all_goals
        refine fits_idle h stay (a := ()) (s' := mix (bare t.s) t.book) (fun hid => ?_) ?_ fun k _ _ => ?_
        · simp only [adversary, show (t.dress hid).stand j n = _ from q]; rfl
        · simp only [adversary, mix, bare, q]
        · simp only [verdict, mix, bare, q]
          rw [mean_call_pure (a := ((), t.s, t.v)) _ _ _ (by simp only [preparing, q])]

theorem mean_asked {α β : Type} {x : Ask G Δ.rule} (f : x.Ans → β) (m : Prog G.Hash (Hash.Ans G) α) (k : α → x.Ans × State G Δ.rule)
    {u} (h : preparing M L B A Δ.rule x u = k <$> m) (T φ) : mean (lawWith (below' M L A Δ) (f <$> call (R := Ask.Ans) x) (u, T)) φ =
      mean (lawWith G.oracle.answer m T) fun r => φ (f (k r.1).1, (k r.1).2, r.2) := by
  rw [mean_lawWith_map, lawWith_call]
  refine (mean_map ..).trans ?_
  rw [h, mean_lawWith_map]
theorem step_all (g : Given X M K L A) (hu : Good X L A t) (x : G.Both) {F : Both.Ans G x × G.Func × G.oracle.σ → ℝ≥0∞}
    {F' : Both.Ans G x × (G.Dg → Option (Page K)) × State G Δ.rule × G.oracle.σ → ℝ≥0∞} (hF : Agree X L A F F') (T) :
    t.mean L A (fun s => mean ((func X M).answer x (s, T)) F) =
      mean ((simulated K L A M X).answer x (t.book, (t.s, t.v), T)) F' := by
  rcases x with c | c
  · refine Eq.trans (congrArg _ (funext fun s => mean_map ..))
      ((side_step _ (user X c) (user_side hu c).1 (user_side hu c).2 hF T).trans (Eq.trans ?_ (mean_map ..).symm))
    rw [mean_lawWith_map, lawWith_call]
    change _ = mean (PMF.map _ (lawWith G.oracle.answer ((fun a => (a.1, a.2, t.v)) <$> user X c t.s) T)) _
    refine Eq.trans ?_ (mean_map _ _ _).symm
    exact (mean_lawWith_map G.oracle.answer (fun r => F' (r.1.1, t.book, r.1.2, r.2)) (fun a => (a.1, a.2, t.v)) (user X c t.s) T).symm
  refine Eq.trans (congrArg _ (funext fun s => mean_map ..)) (Eq.trans ?_ (mean_map ..).symm)
  rw [lawWith_via]
  refine Eq.trans ?_ (congrArg (fun h => mean (lawWith h _ _) _) (funext fun y => funext fun u => (lawWith_call ..).symm))
  change _ = mean (lawWith (below' M L A Δ) (simulator K L A M c t.book) ((t.s, t.v), T)) fun r => F' (r.1.1, r.1.2, r.2)
  by_cases hc : Plays c
  · rw [simulator_eq _ _ _ _ _ _ hc, mean_call_pure (a := (bare t.s, t.s, t.v)) _ _ _ rfl]
    exact fits_body g hu hc F F' hF T
  cases c
  all_goals first | exact (hc trivial).elim | skip
  case hash z =>
    refine (side_step ((·, t.s) <$> call z) (adversary M (.hash z)) (fun hid => by rw [Functor.map_map]; rfl)
      (fun _ => ⟨hu, rfl⟩) hF T).trans ((mean_lawWith_map ..).trans ?_)
    exact (mean_asked (M := M) (L := L) (A := A) (u := (t.s, t.v)) (x := .hash z) (·, t.book) (call z) (·, t.s, t.v) rfl T
        fun r => F' (r.1.1, r.1.2, r.2)).symm
  case fix k =>
    exact (side_step _ (adversary M _) (adversary_side g hu (by simp)).1 (adversary_side g hu (by simp)).2 hF T).trans
      (mean_asked (M := M) (L := L) (A := A) (u := (t.s, t.v)) (x := .fix k) (·, t.book) (adversary M (.fix k) t.s) (fun a => (a.1, a.2, t.v)) rfl T
        fun r => F' (r.1.1, r.1.2, r.2)).symm
  case points =>
    exact (side_step _ (adversary M _) (adversary_side g hu (by simp)).1 (adversary_side g hu (by simp)).2 hF T).trans
      (mean_asked (M := M) (L := L) (A := A) (u := (t.s, t.v)) (x := .points) (·, t.book) (adversary M .points t.s) (fun a => (a.1, a.2, t.v)) rfl T
        fun r => F' (r.1.1, r.1.2, r.2)).symm
  case go i n =>
    exact (side_step _ (adversary M _) (adversary_side g hu (by simp)).1 (adversary_side g hu (by simp)).2 hF T).trans
      (mean_asked (M := M) (L := L) (A := A) (u := (t.s, t.v)) (x := .go i n) (·, t.book) (adversary M (.go i n) t.s) (fun a => (a.1, a.2, t.v)) rfl T
        fun r => F' (r.1.1, r.1.2, r.2)).symm

theorem _root_.ExactSeeds.SlotBatch.Prep.Proof.realizes : Realizes := fun G _ X M N B Δ K L A _ ok hB size hp α E => ext_mean fun φ => by
  have g : Given X M K L A := ⟨ok, hB, size, hp⟩
  let t₀ : St K := ⟨fun _ => none, ⟨fun _ => Classical.arbitrary _, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle,
    fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩, fun _ => none,
    fun _ => Classical.arbitrary _⟩
  have key (T) := mean_kernel (σ := G.Func × G.oracle.σ) (σ' := (G.Dg → Option (Page K)) × State G Δ.rule × G.oracle.σ)
    (func X M).answer (simulated K L A M X).answer
    (fun u : St K × G.oracle.σ => (Subgaussian.pi (u.1.coord L A)).map fun hid => (u.1.dress hid, u.2))
    (fun u => (u.1.book, (u.1.s, u.1.v), u.2)) (fun u => Good X L A u.1) (fun x F F' hF u hu => (mean_map ..).trans
      (step_all g hu x (fun a t T h => (mean_map _ _ fun s => F (a, s)).symm.trans (hF a (t, T) h)) u.2))
    (fun r => φ r.1) (fun r => φ r.1) (fun a _ _ => mean_const _ (φ a)) E (t₀, T)
    ⟨⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun _ _ => rfl⟩, nofun⟩
  rw [Env.mean_law, Env.mean_law]
  change mean ((unif (G.Dg → G.Stream)).bind fun hid => G.oracle.start.map fun T => (t₀.dress hid, T)) _ =
    mean ((G.oracle.start.map fun T => ((t₀.s, t₀.v), T)).map (t₀.book, ·)) _
  refine (mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
  refine Eq.trans ?_ (mean_map _ _ _).symm
  refine (congrArg _ (funext fun _ => mean_map _ _ _)).trans ?_
  rw [mean_comm, ← pi_unif]
  exact congrArg _ (funext fun T => (mean_map _ _ _).symm.trans (key T))
end ExactSeeds.SlotBatch.Prep.Proof.Sim
