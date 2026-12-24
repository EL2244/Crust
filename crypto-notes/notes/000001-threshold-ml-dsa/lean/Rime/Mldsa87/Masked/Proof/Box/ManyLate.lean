import Rime.Mldsa87.Masked.Proof.Box.ManyLateForm
open Common.Hop Rime.Mldsa87.MaskedForm.Core.Late
noncomputable section
namespace Rime
namespace Mldsa87
namespace MaskedForm
namespace Core
namespace Late
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Core.Many
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {G : Bytes → Out} {κ κ' β : Type} {m : ℕ} {i : Fin ρ.n}
abbrev Mid (ρ : Row) (W : World ρ.n) := Many.State ρ W (Box ρ W)
def lefts (s : Mid ρ W) := prodL (s.contents.map (left s.k.A))
def rights (s : Mid ρ W) := prodL (s.contents.map (right s.k.A s.shares))
def Inv (s : Mid ρ W) : Prop := (∀ c ∈ s.contents, Ok c) ∧ (s.contents ≠ [] → ∀ j ∉ W.C, (s.shares j).isSome)
theorem length_of {l : List κ} {K : κ → PMF κ'} {v} (hv : v ∈ (prodL (l.map K)).support) : v.length = l.length := by
  rw [← (prodL_support hv).length_eq, List.length_map]
theorem from_at {l : List κ} {K : κ → PMF κ'} {v b} (hv : v ∈ (prodL (l.map K)).support) (hb : v[m]? = some b) :
    ∃ c, l[m]? = some c ∧ b ∈ (K c).support := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  have h' : m < l.length := length_of hv ▸ h
  exact ⟨l[m], List.getElem?_eq_getElem h', by simpa using (prodL_support hv).get (i := m) (by simpa using h') h⟩
theorem at_set {l : List κ} (K : κ → PMF κ') {c} (hc : l[m]? = some c) (c' : κ) (Ψ : List κ' → ℝ≥0∞) :
    mean (prodL ((l.set m c').map K)) Ψ = mean (K c') fun b => mean (prodL (l.map K)) fun v => Ψ (v.set m b) := by
  rw [List.map_set, prodL_set _ _ (by simpa using (List.getElem?_eq_some_iff.1 hc).1)]
theorem redraw {l : List κ} (K : κ → PMF κ') {c} (hc : l[m]? = some c) (Ψ : List κ' → ℝ≥0∞) :
    mean (prodL (l.map K)) Ψ = mean (K c) fun b => mean (prodL (l.map K)) fun v => Ψ (v.set m b) := by
  rw [← at_set K hc c]; obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hc; rw [List.set_getElem_self]
theorem set_at {l : List κ} {K : κ → PMF κ'} {v c} (hv : v ∈ (prodL (l.map K)).support) (hc : l[m]? = some c) (b) : (v.set m b)[m]? = some b :=
  List.getElem?_set_self (length_of hv ▸ (List.getElem?_eq_some_iff.1 hc).1)
theorem mem_left {A} {c b : Box ρ W} (h : b ∈ (left A c).support) : ∃ X, b = again c X := by
  obtain ⟨X, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact ⟨X, e.symm⟩
theorem mem_right {A sh} {c : Box ρ W} {b} (h : b ∈ (right A sh c).support) : ∃ U, b = view A sh c U := by
  obtain ⟨X, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact ⟨X, e.symm⟩
variable {s : Mid ρ W} {F : β × Mid ρ W → ℝ≥0∞} {F' : β × Many.State ρ W (Content ρ W) → ℝ≥0∞}
def Next (F : β × Mid ρ W → ℝ≥0∞) (F' : β × Many.State ρ W (Content ρ W) → ℝ≥0∞) : Prop := ∀ y s, Inv s →
  mean ((lefts s).map (fill s · s.set)) (fun t => F (y, t)) ≤ mean ((rights s).map (fill s · s.set)) fun t => F' (y, t)
theorem Next.keep (H : Next F F') (ok : Inv s) (s' : Mid ρ W) (hc : s'.contents = s.contents) (hk : s'.k = s.k)
    (hs : s.contents = [] ∨ s'.shares = s.shares) (y : β) :
    mean (lefts s) (fun v => F (y, fill s' v s'.set)) ≤ mean (rights s) fun v => F' (y, fill s' v s'.set) := by
  have := H y s' ⟨hc ▸ ok.1, fun h => by rw [hs.resolve_left (hc ▸ h)]; exact ok.2 (hc ▸ h)⟩
  rw [mean_map, mean_map, lefts, rights, hc, hk] at this
  rcases hs with h | h
  · simpa only [lefts, rights, h, List.map_nil] using this
  · rwa [h] at this
theorem Next.one (H : Next F F') (ok : Inv s) {c} (hc : s.contents[m]? = some c) (y : β) (t : Cover) (c' : Box ρ W) (ok' : Ok c') :
    mean (left s.k.A c') (fun b => mean (lefts s) fun v => F (y, fill s (v.set m b) t)) ≤
    mean (right s.k.A s.shares c') fun b => mean (rights s) fun v => F' (y, fill s (v.set m b) t) := by
  have := H y (fill s (s.contents.set m c') t) ⟨fun d hd => (List.mem_or_eq_of_mem_set hd).elim (ok.1 d) (· ▸ ok'),
    fun _ => ok.2 (List.ne_nil_of_mem (List.mem_of_getElem? hc))⟩
  rw [mean_map, mean_map] at this
  exact ((at_set _ hc c' _).symm.trans_le this).trans_eq (at_set _ hc c' _)
theorem bind_le {off} {F F'} (H : Next F F') (ok : Inv s) :
    mean (lefts s) (fun v => mean (fixed G (Many.held C' .fresh (.bind m i off) (fill s v s.set))) F) ≤
    mean (rights s) fun v => mean (fixed G (staged C' .real (.bind m i off) (fill s v s.set))) F' := by
  by_cases idle : s.img = none ∨ ∀ c ∈ s.contents[m]?, ¬ (¬ s.lost ∧ i ∈ c.honest ∧ c.x i = none)
  · refine le_trans (mean_congr _ fun v hv => ?_).le ((H.keep ok s rfl rfl (.inr rfl) none).trans (mean_congr _ fun v hv => ?_).le)
    · rw [held_idle (r := fill s v s.set) (idle.imp_right fun h b hb => ?_), fixed_pure, mean_pure]
      obtain ⟨c, hc, e⟩ := from_at hv hb; obtain ⟨X, rfl⟩ := mem_left e
      rw [again_none]; exact h c hc
    · rw [staged_idle (r := fill s v s.set) (idle.imp_right fun h b hb => ?_), fixed_pure, mean_pure]
      obtain ⟨c, hc, e⟩ := from_at hv hb; obtain ⟨U, rfl⟩ := mem_right e
      exact fun k => h c hc ⟨k.1, k.2.1, Option.map_eq_none_iff.1 k.2.2⟩
  simp only [not_or, not_forall, not_not] at idle
  obtain ⟨hi, c, hc, nl, hh, hx⟩ := idle
  obtain ⟨img, hi⟩ := Option.ne_none_iff_exists'.1 hi
  have okc := ok.1 c (List.mem_of_getElem? hc)
  rw [lefts, rights, redraw _ hc, redraw (right _ _) hc, right_open (okc.unpicked hh hx)]
  have eL (X) (x : Fin ρ.K → Pair) : (¬ (again c X).spoilt ∧ ∀ j ∈ (again c X).honest, ((put (again c X) i x).x j).isSome) ↔
      c.spoilt = false ∧ ∀ j ∈ c.honest, j ≠ i → (c.x j).isSome := and_congr (Bool.not_eq_true _).to_iff (forall₂_congr fun j _ => by
    by_cases e : j = i
    · subst e; simp [put]
    · simp [put, e, again_some])
  have eR (w) : (¬ (bare s.k.A c).spoilt ∧ ∀ j ∈ (bare s.k.A c).honest, ((putW (bare s.k.A c) i w).w j).isSome) ↔
      c.spoilt = false ∧ ∀ j ∈ c.honest, j ≠ i → (c.x j).isSome := and_congr (Bool.not_eq_true _).to_iff (forall₂_congr fun j _ => by
    by_cases e : j = i
    · subst e; simp [putW]
    · simp [putW, e, bare])
  have cR : ¬ s.lost ∧ i ∈ (bare s.k.A c).honest ∧ (bare s.k.A c).w i = none := ⟨nl, hh, by simp [bare, hx]⟩
  by_cases last : c.spoilt = false ∧ ∀ j ∈ c.honest, j ≠ i → (c.x j).isSome
  · refine le_trans (mean_congr _ fun b hb => ?_).le ((bind_last okc hh hx last.1 last.2 (unif (Fin ρ.K → Fin 8 → Out))
      (pickOf s.k (∑ C, img C) c.mu off) _ _ fun w o => H.one ok hc (highs w) (wrote s.k s.set c.mu off w o)).trans (Eq.le ?_))
    · obtain ⟨X, rfl⟩ := mem_left hb
      refine (mean_congr _ fun v hv => (held_bind (b := again c X) (r := fill s (v.set m (again c X)) s.set) hi (set_at hv hc _) ⟨nl, hh, (again_none ..).2 hx⟩ F).trans
        (mean_congr _ fun x _ => if_pos ((eL X x).2 last))).trans ?_
      simp only [fill, List.set_set]
      exact (mean_comm ..).trans (mean_congr _ fun x _ => mean_comm ..)
    · refine Eq.symm ((mean_congr _ fun v hv => (staged_bind (r := fill s (v.set m (bare s.k.A c)) s.set) hi (set_at hv hc _) cR F').trans
        (mean_congr _ fun w _ => if_pos ((eR w).2 last))).trans ?_)
      simp only [fill, List.set_set]
      exact (mean_comm ..).trans (mean_congr _ fun w _ => (mean_comm ..).trans (mean_congr _ fun o _ => mean_comm ..))
  · refine le_trans (mean_congr _ fun b hb => ?_).le ((bind_some okc hh hx _ _ fun w => H.one ok hc (highs w) s.set).trans (Eq.le ?_))
    · obtain ⟨X, rfl⟩ := mem_left hb
      refine (mean_congr _ fun v hv => (held_bind (b := again c X) (r := fill s (v.set m (again c X)) s.set) hi (set_at hv hc _) ⟨nl, hh, (again_none ..).2 hx⟩ F).trans
        (mean_congr _ fun x _ => if_neg fun k => last ((eL X x).1 k))).trans ?_
      simp only [fill, List.set_set]; exact mean_comm ..
    · refine Eq.symm ((mean_congr _ fun v hv => (staged_bind (r := fill s (v.set m (bare s.k.A c)) s.set) hi (set_at hv hc _) cR F').trans
        (mean_congr _ fun w _ => if_neg fun k => last ((eR w).1 k))).trans ?_)
      simp only [fill, List.set_set]; exact mean_comm ..
theorem sign_le {c₀} {F F'} (H : Next F F') (ok : Inv s) :
    mean (lefts s) (fun v => mean (fixed G (Many.held C' .fresh (.sign m i c₀) (fill s v s.set))) F) ≤
    mean (rights s) fun v => mean (fixed G (staged C' .real (.sign m i c₀) (fill s v s.set))) F' := by
  by_cases idle : ∀ c ∈ s.contents[m]?, c.x i = none ∨ s.shares i = none ∨ (c.flags i).isSome
  · refine le_trans (mean_congr _ fun v hv => ?_).le ((H.keep ok s rfl rfl (.inr rfl) none).trans (mean_congr _ fun v hv => ?_).le)
    · rw [held_skip (r := fill s v s.set) fun b hb => ?_, fixed_pure, mean_pure]
      obtain ⟨c, hc, e⟩ := from_at hv hb; obtain ⟨X, rfl⟩ := mem_left e
      rw [again_none]; exact idle c hc
    · rw [staged_skip (r := fill s v s.set) fun b hb => ?_, fixed_pure, mean_pure]
      obtain ⟨c, hc, e⟩ := from_at hv hb; obtain ⟨U, rfl⟩ := mem_right e
      exact (idle c hc).imp Option.map_eq_none_iff.2 (Or.imp_right (mem_signed (A := s.k.A)).2)
  simp only [not_or, not_forall] at idle
  obtain ⟨c, hc, hx, hE, hf⟩ := idle
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨E, hE⟩ := Option.ne_none_iff_exists'.1 hE
  have ns : i ∉ (bare s.k.A c).signed := fun k => hf (mem_signed.1 k)
  replace hf := Option.not_isSome_iff_eq_none.1 hf
  have okc := ok.1 c (List.mem_of_getElem? hc)
  have w : (bare s.k.A c).w i = some (imgs s.k.A x) := by simp [bare, hx]
  rw [lefts, rights, redraw _ hc, redraw (right _ _) hc]
  rcases hp : c.picks with _ | p
  · rw [right_open hp]
    refine le_trans (mean_congr _ fun b hb => ?_).le ((sign_open okc hp hf hx (shareOf E i c.S) (steered c₀) _ _
      fun f => H.one ok hc (some fun k => (none, f k, none)) s.set).trans (Eq.le ?_))
    · obtain ⟨X, rfl⟩ := mem_left hb
      have : (again c X).x i = some (xs (again c X) i) := by
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((again_some X i).trans (by simp [hx] : (c.x i).isSome = true))
        rw [xs, hy]; rfl
      refine (mean_congr _ fun v hv => held_open (r := fill s (v.set m (again c X)) s.set) (set_at hv hc _) this hE hf hp F).trans ?_
      simp only [fill, List.set_set]; exact mean_comm ..
    · refine Eq.symm ((mean_congr _ fun v hv => staged_open (r := fill s (v.set m (bare s.k.A c)) s.set) (set_at hv hc _) w hE ns rfl F').trans ?_)
      simp only [fill, List.set_set]; exact mean_comm ..
  · rw [left_done (by simp [hp])]
    refine le_trans (Eq.le ?_) ((sign_done okc hp hf hx _ _ fun r => H.one ok hc (some r) s.set).trans (mean_congr _ fun b hb => ?_).le)
    · refine (mean_congr _ fun v hv => held_done (r := fill s (v.set m c) s.set) (set_at hv hc _) hx hE hf hp F).trans ?_
      simp only [fill, List.set_set]; exact mean_comm ..
    · obtain ⟨U, rfl⟩ := mem_right hb
      refine Eq.symm ((mean_congr _ fun v hv => staged_done (r := fill s (v.set m (view s.k.A s.shares c U)) s.set) (set_at hv hc _)
        (show (view s.k.A s.shares c U).w i = _ from w) hE (show i ∉ (view s.k.A s.shares c U).signed from ns) (by simp [view, hp]) F').trans ?_)
      simp only [fill, List.set_set]; rfl
theorem deal_fill (img) (v : List κ') : deal C' img (fill s v s.set) = ((deal C' img s).1, fill (deal C' img s).2 v (deal C' img s).2.set) := by
  unfold deal; change (if s.asked ∧ s.img = none then _ else _) = _; split_ifs <;> rfl
theorem load_fill (s : Mid ρ W) (E) : ∃ y sh l, (∀ (κ' : Type) (v : List κ'), Many.load C' i E (fill s v s.set) =
    (y, fill { s with shares := sh, lost := l } v s.set)) ∧ (sh = s.shares ∨ i ∉ W.C ∧ s.shares i = none) := by
  obtain ⟨k, a, _ | img, sh, l, c, t⟩ := s
  · exact ⟨_, _, _, fun _ _ => rfl, .inl rfl⟩
  by_cases h : i ∉ W.C ∧ sh i = none
  swap; · exact ⟨_, _, _, fun _ _ => if_neg h, .inl rfl⟩
  by_cases h' : (∀ C ∈ held (G := Masked.setting ρ W) i, image k.A ((if i ∈ C'.1 then E else update E C' k.s) C) = img C) ∧
      ∀ S : SignerSet (Masked.setting ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf (if i ∈ C'.1 then E else update E C' k.s) i S)
  · exact ⟨true, update sh i (some (if i ∈ C'.1 then E else update E C' k.s)), l, fun _ _ => (if_pos h).trans (if_pos h'), .inr h⟩
  · exact ⟨_, _, _, fun _ _ => (if_pos h).trans (if_neg h'), .inl rfl⟩
theorem step_le (x : Sums.Call ρ W) {F F'} (H : Next F F') (ok : Inv s) :
    mean (lefts s) (fun v => mean (fixed G (Many.held C' .fresh x (fill s v s.set))) F) ≤
    mean (rights s) fun v => mean (fixed G (staged C' .real x (fill s v s.set))) F' := by
  rcases x with y | _ | img | ⟨i, E⟩ | ⟨S, mu⟩ | ⟨m, i, off⟩ | ⟨m, i, c₀⟩
  · simp only [Many.held, staged, fixed_map, mean_map]
    exact ((mean_comm _ (fixed G (read s.k.g s.set y)) _).trans_le (mean_mono _ fun r _ => H.keep ok s rfl rfl (.inr rfl) r)).trans_eq
      (mean_comm ..)
  · simp only [Many.held, staged, fixed_pure, mean_pure]; exact H.keep ok { s with asked := true } rfl rfl (.inr rfl) (if s.asked then none else some s.k.r)
  · simp only [Many.held, staged, fixed_pure, mean_pure, deal_fill]
    refine H.keep ok _ ?_ ?_ (.inr ?_) _ <;> unfold deal <;> split_ifs <;> rfl
  · obtain ⟨y, sh, l, e, h⟩ := load_fill (C' := C') (i := i) s E
    simp only [Many.held, staged, fixed_pure, mean_pure, e]
    refine H.keep ok { s with shares := sh, lost := l } rfl rfl (h.symm.imp_left fun h => not_not.1 fun k => ?_) y
    simpa [h.2] using ok.2 k i h.1
  · simp only [Many.held, staged, fixed_pure, mean_pure]
    by_cases h : s.contents.length < W.qS ∧ ∀ i ∉ W.C, (s.shares i).isSome
    · let c : Box ρ W := ⟨S, mu, fun _ => none, none, false, fun _ => none⟩
      have := H true (fill s (s.contents ++ [c]) s.set) ⟨fun d hd => (List.mem_append.1 hd).elim (ok.1 d) fun e => by
        rw [List.mem_singleton.1 e]; exact ⟨by simp [c], by simp [c], by simp [c], fun _ _ _ => rfl⟩, fun _ => h.2⟩
      simp only [mean_map, lefts, rights, fill, List.map_append, List.map_singleton, prodL_append] at this
      refine le_trans (mean_congr _ fun v hv => ?_).le (this.trans (mean_congr _ fun v hv => ?_).le)
      · rw [Many.start, if_pos (by rwa [show (fill s v s.set).contents.length = _ from length_of hv]), left, mean_map]
        simp only [again, Open, c, Option.isSome_none, Bool.false_eq_true, and_false, if_false, mean_const]; rfl
      · rw [Many.start, if_pos (by rwa [show (fill s v s.set).contents.length = _ from length_of hv]), right_open rfl]
        simp only [bare, c, Option.map_none, Option.isSome_none, Bool.false_eq_true, filter_false]; rfl
    · refine le_trans (mean_congr _ fun v hv => ?_).le ((H.keep ok s rfl rfl (.inr rfl) false).trans (mean_congr _ fun v hv => ?_).le) <;>
        rw [Many.start, if_neg (by rwa [show (fill s v s.set).contents.length = _ from length_of hv])]
  · exact bind_le H ok
  · exact sign_le H ok
theorem ending_le {w : κ → Bytes → Prop} {w' : κ' → Bytes → Prop} {v v'} (o) (h : ∀ x, (∀ c ∈ v, w c x) → ∀ c ∈ v', w' c x) :
    fixed G (Many.ending w o (fill s v s.set)) true ≤ fixed G (Many.ending w' o (fill s v' s.set)) true := by
  obtain ⟨k, a, _ | img, sh, l, c, t⟩ := s
  · exact le_rfl
  · simp only [Many.ending, fill, Option.elim, fixed_map, map_true]
    refine avg_le_avg fun r _ => ?_
    unfold indB; split_ifs with p q
    · rfl
    · obtain ⟨l, x, hx, e⟩ := of_decide_eq_true p; exact (q (decide_eq_true ⟨l, x, hx, h x e⟩)).elim
    all_goals exact zero_le
theorem lazy_mono {p p' : P Bool} (h : ∀ G, fixed G p true ≤ fixed G p' true) :
    lazy (fun _ : Bytes => unif Out) p (fun _ => none) true ≤ lazy (fun _ : Bytes => unif Out) p' (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le (fun _ : Bytes => unif Out) p p' (pure false) 1 0 fun G => by
    rw [one_mul, add_zero]; exact (h G).trans le_self_add
end Late
open Classical Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Core.Late
theorem Many.stages : Many.Stages := fun ρ W C' φ _ _ B weak _ _ _ => by
  refine (chance_on ..).trans_le (le_of_le_of_eq (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_on ..).symm)
  refine lazy_mono fun G => ?_
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true, show decide (Stage.fresh ≠ .early) = true from rfl]
  simp only [fixed_run]
  simp only [Many.first, fixed_bind, Late.fixed_sample, fixed_pure, avg_eq_mean, mean_bind, mean_pure]
  refine mean_mono _ fun k _ => ?_
  have := val_two (l := fun x s => fixed G (Many.held C' .fresh x s)) (r := fun x s => fixed G (Many.staged C' .real x s))
    (fun s : Mid ρ W => (lefts s).map (Late.fill s · s.set)) (fun s => (rights s).map (Late.fill s · s.set)) Late.Inv
    (f := fun a s => fixed G (Many.ending (fun c x => if weak then x.take 64 ≠ c.mu.bytes else
      ∀ p ∈ c.picks, ∀ k, c.Released k → ∀ y ∈ p k, y.point ≠ x) a s) true)
    (f' := fun a s => fixed G (Many.ending (fun c x => if weak then x.take 64 ≠ c.mu.bytes else
      ∀ p ∈ c.plan, ∀ k, c.Released k → ∀ y ∈ (p k).1, y.point ≠ x) a s) true)
    (fun a s ok => ?_) (fun x s F F' ok H => by rw [mean_map, mean_map]; exact step_le x H ok) (B (k.rho, k.A))
    ⟨k, false, none, fun _ => none, true && decide (¬ (φ.Good k.A ∧ φ.Even k.g)), [], fun _ => none⟩ ⟨by simp, by simp⟩
  · simp only [lefts, rights, List.map_nil, prodL, mean_map, mean_pure] at this; exact this
  rw [mean_map, mean_map]
  refine mean_le _ fun v hv => (mean_const (rights s) _).ge.trans (mean_mono _ fun v' hv' => ending_le a fun x h b hb => ?_)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  obtain ⟨c, hc, e⟩ := from_at hv' hn
  obtain ⟨U, rfl⟩ := Late.mem_right e
  have lt : n < v.length := by rw [length_of hv]; exact (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨c', hc', e'⟩ := from_at hv (List.getElem?_eq_getElem lt)
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  obtain ⟨X, e'⟩ := Late.mem_left e'
  have := h _ (List.getElem_mem lt)
  rw [e'] at this
  cases weak
  · intro p hp k rel y hy
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    have hy' : q k = some y := by
      rcases e : q k with _ | z <;> simp only [planOf, e, Option.elim, Option.mem_def] at hy
      · cases hy
      · exact hy
    exact this q hq k ((released_view hq U k hy').1 rel) y hy'
  · exact this
end Core
end MaskedForm
end Mldsa87
end Rime
