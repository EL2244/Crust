import ExactSeeds.Prep.Proof.KeyRealJudge
import ExactSeeds.Prep.Proof.RealTop
/-! # The functionality of the engine realizes key generation -/
noncomputable section
namespace ExactSeeds.Prep.Key.Sim
open Classical Finset Function KeyBatch
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open Prep.Proof.Sim (Tame mean_pi_split pi_mem pi_unif pick_plus known_pick pick_pick streams_eq values_hand note_self put_cases)
open ExactSeeds.Proof.Batch (leaves_any mean_kernel)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {c g : ℕ} {K : Key.Link G c g} {X : G.Profile} {L : Key.Reading G} {A : Rho → Mat}
  {M : G.Program → G.Matching}
  {t : St G c g}
open Prep.Proof.Sim (Plays bare_going bare_joined)
theorem adversary_side (hg : Given K X L A M) (h : Good K X A t) {x : G.Adv} (hc : (∃ k, x = .fix k) ∨ x = .points ∨ ∃ i n, x = .go i n) :
    (∀ hid, adversary M x (t.dress hid) = (fun r => (r.1, (t.side r.2).dress hid)) <$> adversary M x t.s) ∧
    Leaves (fun r => Good K X A (t.side r.2) ∧ (t.side r.2).coord K = t.coord K) (adversary M x t.s) := by
  have i := h.1
  rcases hc with ⟨k, rfl⟩ | rfl | ⟨j, n, rfl⟩
  · cases e : t.s.known with
    | some k' =>
      have same : some (t.s.known.getD k) = t.s.known := by rw [e]; rfl
      refine ⟨fun hid => congrArg (fun s => pure ((), s)) ?_, ?_⟩
      · show ({ t.dress hid with known := some (t.s.known.getD k) } : G.Func) =
          (t.side { t.s with known := some (t.s.known.getD k) }).dress hid
        rw [same]; rfl
      show _ ∧ _
      rw [same]; exact ⟨h, rfl⟩
    | none =>
      have r (rid) : t.s.records rid = none := by
        by_contra c
        obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.1 c
        simpa [e] using (i.record rid R hR).known
      have b (rid) : t.book rid = none := by
        by_contra c
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 c
        simpa [r] using i.booked rid y hy
      refine ⟨fun hid => congrArg (fun s => pure ((), s)) ?_, ⟨⟨fun j a => ⟨(i.salt j a).1, rfl⟩, fun rid R a => by simp [St.side, r] at a,
        i.store, i.joining, i.going, i.went, i.booked, i.values⟩, fun rid y _ a => by simp [St.side, b] at a⟩,
        funext fun rid => by simp only [St.coord, St.side, b, Option.elim]⟩
      simp only [St.dress, St.side, b, Option.elim]
  · exact ⟨fun _ => rfl, h, rfl⟩
  · refine ⟨fun hid => congrArg (fun s => pure ((), s)) ?_, ?_⟩
    · rw [show (t.dress hid).stand = t.s.stand from rfl]
      cases t.s.stand j n
      case joined rid =>
        have := dress_view i hid rid
        dsimp only
        cases a : (t.dress hid).records rid <;> cases b : t.s.records rid <;> rw [a, b] at this
        · rfl
        · cases this
        · cases this
        obtain ⟨-, e₁, e₂, -⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa using this
        dsimp only
        rw [apply_ite fun s => (t.side s).dress hid]
        exact if_congr (by unfold Setting.Record.Joined; rw [e₁, e₂]) (by rw [e₁]; rfl) rfl
      all_goals rfl
    · show _ ∧ _
      dsimp only
      split
      next rid e =>
        split
        next R hR =>
          split_ifs with J
          · refine h.keep rfl rfl rfl i.salt i.store (fun j' n' m a => ?_) (fun j' n' m r a => ?_) fun j' n' y a => ?_
            · rcases put_cases a with ⟨-, -, a⟩ | a
              exacts [(nomatch a), i.joining _ _ _ a]
            · rcases put_cases a with ⟨u, -, w⟩ | w
              · cases w; exact ⟨u ▸ i.joining _ _ _ e, R, hR, J⟩
              · exact i.going _ _ _ _ w
            · rcases put_cases a with ⟨-, -, w⟩ | w
              · cases w; exact tamed ((i.record rid R hR).plain hg).1
              · exact i.went _ _ _ w
          · exact ⟨h, rfl⟩
        exact ⟨h, rfl⟩
      exact ⟨h, rfl⟩

variable (K M) in
def paged (s : G.Func) (x : G.Adv) (book : Book G c g) (rid : G.Dg) (y : Page G c g) : Acts G (Adv.Ans G x × Book G c g) :=
  (if x = .spoil rid ∧ y.R.first = none ∧ y.a = none then mends K s rid y else pure y) >>= fun y =>
    (if y.a = none then unspoiled K M s rid x y else onPage M s rid x y) >>= tail K s book rid
variable (K M) in
def body (s : G.Func) (x : G.Adv) (book : Book G c g) : Acts G (Adv.Ans G x × Book G c g) :=
  match (about s x).bind fun rid => (s.records rid).bind fun R => if R.Joined then some (rid, R) else none with
  | none => (fun r => (r.1, book)) <$> plays M s x s
  | some (rid, R) => (book rid).elim ((⟨·, R, none, none⟩) <$> sample (openings c g)) pure >>= paged K M s x book rid
theorem simulator_eq {x : G.Adv} {book : Book G c g} (h : Plays x) :
    simulator K M x book = call (R := Ask.Ans) .look >>= fun s => body K M s x book := by
  cases x
  all_goals first | exact h.elim | rfl
/-- A call on a name that all have joined. -/
theorem fits_paged (hg : Given K X L A M) (h : Good K X A t) {x : G.Adv} (hc : Plays x) {rid R} (hR : t.s.records rid = some R)
    (j : R.Joined) (ab : about (bare t.s) x = some rid) : Fits K X L A M t x ((t.book rid).elim
      ((⟨·, { R with car := 0, las := 0, priv := fun j => blank (R.priv j) }, none, none⟩) <$> sample (openings c g)) pure >>=
      paged K M (bare t.s) x t.book rid) := by
  have main {t' : St G c g} {y} (a : At K X A t' t.book (bare t.s) rid y R) (s : Settled K t'.s rid y) (e : t'.s = t.s) :
      Fits K X L A M t' x (paged K M (bare t.s) x t.book rid y) := by
    cases x
    all_goals first | exact hc.elim | skip
    case spoil n =>
      obtain rfl := Option.some.inj ab
      have same (y : Page G c g) : (if y.a = none then unspoiled K M (bare t.s) n (.spoil n) y else onPage M (bare t.s) n (.spoil n) y) =
        onPage M (bare t.s) n (.spoil n) y := ite_self _
      simp only [paged, same]
      split_ifs with u
      · exact fun F F' hF T => a.step_mend u.2.2 (a.ok.first ▸ u.2.1) _ T _ _ fun t' y' R' a' _ m _ _ =>
          fits_spoiled hg a' (.inl m) F F' hF T
      · exact fits_spoiled hg a ((Classical.em (y.a = none)).symm.imp_right fun m => ⟨fun f => u ⟨trivial, f, m⟩, s⟩)
    all_goals rw [paged, if_neg (fun z => nomatch z.1), pure_bind]
    case name n e' =>
      obtain rfl := Option.some.inj ab
      split_ifs <;> exact fits_name hg a s e'
    case «show» n e' =>
      obtain rfl := Option.some.inj ab
      split_ifs with u
      exacts [fits_show hg a s u e', fits_shown hg a s u e']
    all_goals
      simp only [about] at ab
      split at ab
      swap
      · cases ab
      rename_i q
      obtain rfl := Option.some.inj ab
    · split_ifs <;> exact fits_enter hg a s _ _ (e ▸ bare_going.1 q) q (e ▸ rfl)
    · rename_i o _ _ _
      split_ifs with u
      · rcases o with _ | ⟨d, e', got, z⟩
        · exact fits_failed hg a s _ (.inl rfl) (e ▸ bare_going.1 q) q
        · exact fits_judge hg a s u d e' got z (e ▸ bare_going.1 q) fun d => by simp [bare, e]
      · exact fits_failed hg a s _ (.inr u) (e ▸ bare_going.1 q) q
  cases hb : t.book rid with
  | some y =>
    exact main ⟨h.1, fun n z _ => h.2 n z not_false, by rw [← hb, update_eq_self], hR, rfl⟩ (h.2 rid y not_false hb) rfl
  | none =>
    intro F F' hF T
    obtain ⟨e, ok⟩ := step_open hg h.1 hb hR j fun s => mean (lawWith G.oracle.answer (adversary M x s) T) fun r => F (r.1.1, r.1.2, r.2)
    rw [e, Option.elim, bind_map_left, mean_lawWith_sample_seq]
    exact mean_congr _ fun y hy => main (t' := t.set rid _) ⟨(ok y hy).1, rests_set h.2 rfl (note_self hR).symm, rfl, hR, rfl⟩
      (ok y hy).2 rfl F F' hF T
/-- A call that changes no page. -/
theorem fits_idle (h : Good K X A t) {x : G.Adv} {a : Adv.Ans G x} {s s' : G.Func} (mv : Moves K X A t s)
    (real : ∀ hid, adversary M x (t.dress hid) = pure (a, (t.side s).dress hid)) (sim : adversary M x (bare t.s) = pure (a, s'))
    (v : ∀ (k : Unit → Acts G (Adv.Ans G x × Book G c g)) T φ,
      mean (lawWith (below L A M) (hand (bare t.s) x s' >>= k) ((t.s, t.v), T)) φ =
      mean (lawWith (below L A M) (k ()) ((s, t.v), T)) φ) :
    Fits K X L A M t x ((fun r => (r.1, t.book)) <$> plays M (bare t.s) x (bare t.s)) := fun F F' hF T => by
  rw [plays_eq, sim, via_pure, pure_bind, map_bind, v, map_pure, mean_lawWith_pure]
  refine Eq.trans ?_ (hF a (t.side s) T ⟨mv.1, mv.2.2.1 _ h.2⟩)
  exact mean_congr' mv.2.1 fun hid _ => by rw [real, mean_lawWith_pure]
theorem fits_body (hg : Given K X L A M) (h : Good K X A t) {x : G.Adv} (hc : Plays x) :
    Fits K X L A M t x (body K M (bare t.s) x t.book) := by
  unfold body
  split
  swap
  next rid R₀ e =>
    obtain ⟨n, ab, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨R₁, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 a
    split_ifs at e with j
    cases e
    exact fits_paged hg h hc hR (bare_joined.1 j) ab
  next e =>
    have i := h.1
    have stay : Moves K X A t t.s := i.keep rfl rfl (fun _ _ => rfl) (fun _ _ a => .inl a) i.salt i.store i.joining i.going i.went
    have shut {rid} (ab : about (bare t.s) x = some rid) : t.book rid = none ∧ ∀ R, t.s.records rid = some R → ¬ R.Joined := by
      have n (R) (hR : t.s.records rid = some R) : ¬ R.Joined := fun j => by
        rw [ab, Option.bind_some, show (bare t.s).records rid = (t.s.records rid).map _ from rfl, hR, Option.map_some, Option.bind_some,
          if_pos (bare_joined.2 j)] at e
        cases e
      refine ⟨by_contra fun b => ?_, n⟩
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 b
      obtain ⟨R, hR⟩ := i.booked rid y hy
      exact n R hR ((i.record rid R hR).page y hy).joined
    have both {rid} (ab : about (bare t.s) x = some rid) : (∀ hid R, (t.dress hid).records rid = some R → ¬ R.Joined) ∧
        ∀ R, (bare t.s).records rid = some R → ¬ R.Joined := by
      refine ⟨fun hid R a => (shut ab).2 R (dress_none (shut ab).1 hid ▸ a), fun R a => ?_⟩
      obtain ⟨R', hR, rfl⟩ := Option.map_eq_some_iff.1 a
      exact fun j => (shut ab).2 R' hR (bare_joined.1 j)
    have idle {i' n} (ab : about (bare t.s) x = match (bare t.s).stand i' n with | .going rid _ => some rid | _ => none) (rid r) :
        t.s.stand i' n ≠ .going rid r := fun q => by
      obtain ⟨-, R, hR, j⟩ := i.going _ _ _ _ q
      exact (shut (by rw [ab, bare_going.2 q])).2 R hR j
    cases x
    all_goals first | exact hc.elim | skip
    case name rid e' =>
      refine fits_idle h stay (a := ()) (s' := bare t.s) (fun hid => ?_) ?_ fun _ _ _ => rfl
      all_goals
        simp only [adversary]
        split
        next q => first | rw [if_neg fun z => (both rfl).1 _ _ q z.1]; rfl | rw [if_neg fun z => (both rfl).2 _ q z.1]
        rfl
    case «show» rid e' =>
      refine fits_idle h stay (a := 0) (s' := bare t.s) (fun hid => ?_) ?_ fun _ _ _ => rfl
      all_goals
        refine congrArg (fun a => pure (a, _)) (funext fun p => ?_)
        split
        next q => first | exact dif_neg fun z => (both rfl).1 _ _ q z.1 | exact dif_neg fun z => (both rfl).2 _ q z.1
        rfl
    case spoil rid =>
      refine fits_idle h stay (a := none) (s' := bare t.s) (fun hid => ?_) ?_ fun _ _ _ => rfl
      all_goals
        simp only [adversary]
        split
        next q => first | rw [if_neg fun z => (both rfl).1 _ _ q z.2.1]; rfl | rw [if_neg fun z => (both rfl).2 _ q z.2.1]
        rfl
    case enter j n e' off =>
      refine fits_idle h stay (a := 0) (s' := bare t.s) (fun hid => ?_) ?_ fun k _ _ => by
        rw [hand, if_pos rfl, pure_bind]
      all_goals
        simp only [adversary]
        split
        next q _ => first | exact (idle rfl _ _ q).elim | exact (idle rfl _ _ (bare_going.1 q)).elim
        rfl
    case judge j n o =>
      cases q : t.s.stand j n
      case going => exact (idle rfl _ _ q).elim
      case joined rid =>
        have q' : (bare t.s).stand j n = .joined rid := by simp only [bare, q]
        refine fits_idle h (i.over j n) (a := ()) (s' := { bare t.s with stand := Setting.put (bare t.s).stand j n .over })
          (fun hid => ?_) (by simp only [adversary, q']) fun k _ _ => ?_
        · simp only [adversary, show (t.dress hid).stand j n = .joined rid from q]; rfl
        · rw [hand]
          rw [mean_call_pure (a := ((), { t.s with stand := Setting.put t.s.stand j n .over }, t.v)) _ _ _ (by simp only [generating, q])]
      all_goals
        refine fits_idle h stay (a := ()) (s' := bare t.s) (fun hid => ?_) ?_ fun k _ _ => ?_
        · simp only [adversary, show (t.dress hid).stand j n = _ from q]; rfl
        · simp only [adversary, bare, q]
        · rw [hand]
          rw [mean_call_pure (a := ((), t.s, t.v)) _ _ _ (by simp only [generating, q])]

theorem mean_asked {α β : Type} {x : Ask G} (f : x.Ans → β) (m : Prog G.Hash (Hash.Ans G) α) (k : α → x.Ans × State G)
    {u} (h : generating M L A x u = k <$> m) (T φ) : mean (lawWith (below L A M) (f <$> call (R := Ask.Ans) x) (u, T)) φ =
      mean (lawWith G.oracle.answer m T) fun r => φ (f (k r.1).1, (k r.1).2, r.2) := by
  rw [mean_lawWith_map, lawWith_call]
  refine (mean_map ..).trans ?_
  rw [h, mean_lawWith_map]
theorem step_all (hg : Given K X L A M) (hu : Good K X A t) (x : G.Both) {F : Both.Ans G x × G.Func × G.oracle.σ → ℝ≥0∞}
    {F' : Both.Ans G x × Book G c g × State G × G.oracle.σ → ℝ≥0∞} (hF : Agree K X A F F') (T) :
    t.mean K (fun s => mean ((func X M).answer x (s, T)) F) =
      mean ((simulated K L A M X).answer x (t.book, (t.s, t.v), T)) F' := by
  rcases x with x | x
  · refine Eq.trans (congrArg _ (funext fun s => mean_map ..))
      ((side_step _ (user X x) (user_side hg hu x).1 (user_side hg hu x).2 hF T).trans (Eq.trans ?_ (mean_map ..).symm))
    rw [mean_lawWith_map, lawWith_call]
    change _ = mean (PMF.map _ (lawWith G.oracle.answer ((fun a => (a.1, a.2, t.v)) <$> user X x t.s) T)) _
    refine Eq.trans ?_ (mean_map _ _ _).symm
    exact (mean_lawWith_map G.oracle.answer (fun r => F' (r.1.1, t.book, r.1.2, r.2)) (fun a => (a.1, a.2, t.v)) (user X x t.s) T).symm
  refine Eq.trans (congrArg _ (funext fun s => mean_map ..)) (Eq.trans ?_ (mean_map ..).symm)
  rw [lawWith_via]
  refine Eq.trans ?_ (congrArg (fun h => mean (lawWith h _ _) _) (funext fun y => funext fun u => (lawWith_call ..).symm))
  change _ = mean (lawWith (below L A M) (simulator K M x t.book) ((t.s, t.v), T)) fun r => F' (r.1.1, r.1.2, r.2)
  by_cases hc : Plays x
  · rw [simulator_eq hc, mean_call_pure (a := (bare t.s, t.s, t.v)) _ _ _ rfl]
    exact fits_body hg hu hc F F' hF T
  cases x
  all_goals first | exact (hc trivial).elim | skip
  case hash z =>
    refine (side_step ((·, t.s) <$> call z) (adversary M (.hash z)) (fun hid => by rw [Functor.map_map]; rfl)
      (fun _ => ⟨hu, rfl⟩) hF T).trans ((mean_lawWith_map ..).trans ?_)
    exact (mean_asked (M := M) (L := L) (A := A) (u := (t.s, t.v)) (x := .hash z) (·, t.book) (call z) (·, t.s, t.v) rfl T
        fun r => F' (r.1.1, r.1.2, r.2)).symm
  case fix k =>
    exact (side_step _ (adversary M _) (adversary_side hg hu (by simp)).1 (adversary_side hg hu (by simp)).2 hF T).trans
      (mean_asked (M := M) (L := L) (A := A) (u := (t.s, t.v)) (x := .fix k) (·, t.book) (adversary M (.fix k) t.s) (fun a => (a.1, a.2, t.v)) rfl T
        fun r => F' (r.1.1, r.1.2, r.2)).symm
  case points =>
    exact (side_step _ (adversary M _) (adversary_side hg hu (by simp)).1 (adversary_side hg hu (by simp)).2 hF T).trans
      (mean_asked (M := M) (L := L) (A := A) (u := (t.s, t.v)) (x := .points) (·, t.book) (adversary M .points t.s) (fun a => (a.1, a.2, t.v)) rfl T
        fun r => F' (r.1.1, r.1.2, r.2)).symm
  case go i n =>
    exact (side_step _ (adversary M _) (adversary_side hg hu (by simp)).1 (adversary_side hg hu (by simp)).2 hF T).trans
      (mean_asked (M := M) (L := L) (A := A) (u := (t.s, t.v)) (x := .go i n) (·, t.book) (adversary M (.go i n) t.s) (fun a => (a.1, a.2, t.v)) rfl T
        fun r => F' (r.1.1, r.1.2, r.2)).symm

theorem _root_.ExactSeeds.Prep.Proof.keyRealizes : Realizes := fun G _ X M c g K L A _ ok hp α E => ext_mean fun φ => by
  have hg : Given K X L A M := ⟨ok, hp⟩
  let t₀ : St G c g := ⟨fun _ => none, ⟨fun _ => Classical.arbitrary _, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle,
    fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩, fun _ => none⟩
  have key (T) := mean_kernel (σ := G.Func × G.oracle.σ) (σ' := Book G c g × State G × G.oracle.σ)
    (func X M).answer (simulated K L A M X).answer
    (fun u : St G c g × G.oracle.σ => (Subgaussian.pi (u.1.coord K)).map fun hid => (u.1.dress hid, u.2))
    (fun u => (u.1.book, (u.1.s, u.1.v), u.2)) (fun u => Good K X A u.1) (fun x F F' hF u hu => (mean_map ..).trans
      (step_all hg hu x (fun a t T h => (mean_map _ _ fun s => F (a, s)).symm.trans (hF a (t, T) h)) u.2))
    (fun r => φ r.1) (fun r => φ r.1) (fun a _ _ => mean_const _ (φ a)) E (t₀, T)
    ⟨⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun _ _ => rfl⟩, nofun⟩
  rw [Env.mean_law, Env.mean_law]
  change mean ((unif (G.Dg → G.Stream)).bind fun hid => G.oracle.start.map fun T => (t₀.dress hid, T)) _ =
    mean ((G.oracle.start.map fun T => ((t₀.s, t₀.v), T)).map (t₀.book, ·)) _
  refine (mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
  refine Eq.trans ?_ (mean_map _ _ _).symm
  refine (congrArg _ (funext fun _ => mean_map _ _ _)).trans ?_
  rw [mean_comm, ← pi_unif]
  exact congrArg _ (funext fun T => (mean_map _ _ _).symm.trans (key T))
end ExactSeeds.Prep.Key.Sim
