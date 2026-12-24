import Rime.Mldsa87.Proof.Stamped.DrawSign
noncomputable section
namespace Rime.Mldsa87.Share.Draw
open Classical Finset Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (g : Fix ρ W) (g' : Tbl ρ W) (C' : PieceSet (Gs ρ W))
abbrev Left (ρ : Row) (W : World ρ.n) := (Dealt.State (Sg ρ W) × Calls ρ W) × Own ρ
def hostL (x : Dealt.Call (Sg ρ W)) (u : Left ρ W) : PMF (x.Reply × Left ρ W) :=
  (lawWith (hostO g) (noted C' x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
def hostR (x : Dealt.Call (Sg ρ W)) (t : State ρ W) : PMF (x.Reply × State ρ W) := fixed (mix g g') (answer C' early x t)
def Rel (u : Left ρ W) (t : State ρ W) : Prop := t.base = { u.1.1 with links := t.base.links } ∧
  ∃ used spent, Fit used spent u.1.1.links t.links (u.1.2, u.2)
def Dead (u : Left ρ W) : Prop := ¬ Calls.Apart u.1.2
variable {g g' C'}
theorem hostL_request {b : Dealt.State (Sg ρ W)} {K T i l free x G E k} (h : b.group = some G) (h' : b.shares i = some (E, k)) :
    hostL g C' (.request i l free x) ((b, K), T) =
      (ev g i k (Stamped.step G ⟨i, b.ks i, E⟩ (roomOf b G.gid free) x (b.links (i, l))) (K, T)).map fun r => ((r.1.1, r.1.2.2),
        ({ b with links := Function.update b.links (i, l) r.1.2.1, log := r.1.2.2.map (i, ·) ++ b.log }, r.2.1), r.2.2) := by
  simp only [hostL, noted, h, h', lawWith_map, lawWith_serve, PMF.map_comp]
  rfl
theorem hostR_request {t : State ρ W} {i l free x G E k} (h : t.base.group = some G) (h' : t.base.shares i = some (E, k)) :
    hostR g g' C' (.request i l free x) t = (fixed (mix g g')
      (step early G i E k (roomOf t.base G.gid free) (commits t.base.log) x (t.links (i, l)) t.kept)).map fun r => ((r.1.1, r.1.2.2),
        ⟨{ t.base with log := r.1.2.2.map (i, ·) ++ t.base.log }, Function.update t.links (i, l) r.1.2.1, r.2⟩) := by
  simp only [hostR, answer, h, h', Hop.fixed_map]
theorem hostL_other (x : Dealt.Call (Sg ρ W)) (hx : ∀ i l free y, x ≠ .request i l free y) (b K T) (t : State ρ W)
    (e : t.base = { b with links := t.base.links }) : ∃ P : PMF (x.Reply × Dealt.State (Sg ρ W)),
    hostL g C' x ((b, K), T) = P.map (fun r => (r.1, (r.2, K), T)) ∧
    hostR g g' C' x t = P.map (fun r => (r.1, { t with base := { r.2 with links := t.base.links } })) ∧
    ∀ r ∈ P.support, r.2.links = b.links ∧ ∀ G ∈ b.group, r.2.group = some G := by
  have sure {x : Dealt.Call (Sg ρ W)} {r : x.Reply × Dealt.State (Sg ρ W)} (l : hostL g C' x ((b, K), T) = .pure (r.1, (r.2, K), T))
      (l' : hostR g g' C' x t = .pure (r.1, { t with base := { r.2 with links := t.base.links } }))
      (q : r.2.links = b.links ∧ ∀ G ∈ b.group, r.2.group = some G) : ∃ P : PMF (x.Reply × Dealt.State (Sg ρ W)),
      hostL g C' x ((b, K), T) = P.map (fun r => (r.1, (r.2, K), T)) ∧
      hostR g g' C' x t = P.map (fun r => (r.1, { t with base := { r.2 with links := t.base.links } })) ∧
      ∀ r ∈ P.support, r.2.links = b.links ∧ ∀ G ∈ b.group, r.2.group = some G :=
    ⟨.pure r, by rw [l, PMF.pure_map], by rw [l', PMF.pure_map], fun _ h => (PMF.mem_support_pure_iff _ _).1 h ▸ q⟩
  have plain {x : Dealt.Call (Sg ρ W)} {r : x.Reply × Dealt.State (Sg ρ W)} (a : Dealt.answer C' x b = pure r)
      (a' : Dealt.answer C' x t.base = pure (r.1, { r.2 with links := t.base.links }))
      (n : noted C' x (b, K) = (fun r => (r.1, r.2, K)) <$> Dealt.answer C' x b)
      (n' : answer C' early x t = (fun r => (r.1, { t with base := r.2 })) <$> (Dealt.answer C' x t.base).via fun z => sample z.law)
      (q : r.2.links = b.links ∧ ∀ G ∈ b.group, r.2.group = some G) :=
    sure (r := r) (by rw [hostL, n, a]; exact PMF.pure_map ..) (by rw [hostR, n', a']; rfl) q
  rcases t with ⟨⟨rho, A, ks, star, img, shares, lost, group, l', log⟩, links, kept⟩
  rcases b with ⟨_, _, _, _, _, _, _, _, l, _⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl⟩ := Dealt.State.mk.inj e
  cases x with
  | request i l free y => exact (hx _ _ _ _ rfl).elim
  | s x => exact sure (r := (g (.s x), _)) ((congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..)) rfl ⟨rfl, fun _ => id⟩
  | f y => exact sure (r := (g (.f y), _)) ((congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..)) rfl ⟨rfl, fun _ => id⟩
  | tries =>
    by_cases h : star = none
    · refine ⟨(pieceLaw (Gs ρ W) (List.finRange 64)).map fun r => (r.map (·.1), ⟨rho, A, ks, some r, img, shares, lost, group, l, log⟩),
        ?_, ?_, fun r hr => ?_⟩
      · simp only [hostL, noted, Dealt.answer, h, if_true, lawWith_map, PMF.map_comp]
        exact PMF.map_comp ..
      · simp only [hostR, answer, Dealt.answer, h, if_true, PMF.map_comp]
        rfl
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, fun _ => id⟩
    · refine sure (r := (none, _)) ?_ ?_ ⟨rfl, fun _ => id⟩
      · simp only [hostL, noted, Dealt.answer, h, if_false]; exact PMF.pure_map ..
      · simp only [hostR, answer, Dealt.answer, h, if_false]; rfl
  | deal im => rcases star with _ | _ | x <;> cases img <;> exact plain rfl rfl rfl rfl ⟨rfl, fun _ => id⟩
  | load i E k =>
    rcases star with _ | _ | x <;> cases img <;> try exact plain rfl rfl rfl rfl ⟨rfl, fun _ => id⟩
    refine plain rfl ?_ rfl rfl ?_ <;> simp only [Dealt.answer] <;> split_ifs <;> first | rfl | exact ⟨rfl, fun _ => id⟩
  | name gid vs =>
    cases img
    · exact plain rfl rfl rfl rfl ⟨rfl, fun _ => id⟩
    refine plain rfl ?_ rfl rfl ?_ <;> simp only [Dealt.answer] <;> split_ifs with h <;>
      first | rfl | exact ⟨rfl, fun _ => id⟩ | exact ⟨rfl, fun G m => by rw [h.1] at m; cases m⟩
theorem request_or (x : Dealt.Call (Sg ρ W)) : (∃ i l free y, x = .request i l free y) ∨ ∀ i l free y, x ≠ .request i l free y := by
  cases x <;> simp
theorem idle {b : Dealt.State (Sg ρ W)} {K T i l free x} (h : b.group = none ∨ b.shares i = none) :
    hostL g C' (.request i l free x) ((b, K), T) = .pure ((none, []), (b, K), T) := by
  simp only [hostL, noted]
  rcases h with h | h <;> rw [h]
  · exact PMF.pure_map ..
  · cases b.group <;> exact PMF.pure_map ..
theorem keep (x) (u : Left ρ W) (d : Dead u) : ∀ r ∈ (hostL g C' x u).support, Dead r.2 := by
  obtain ⟨⟨b, K⟩, T⟩ := u
  intro r hr
  rcases request_or x with ⟨i, l, free, y, rfl⟩ | hx
  · rcases h : b.group with _ | G
    · rw [idle (.inl h), PMF.mem_support_pure_iff] at hr; subst hr; exact d
    rcases h' : b.shares i with _ | ⟨E, k⟩
    · rw [idle (.inr h'), PMF.mem_support_pure_iff] at hr; subst hr; exact d
    rw [hostL_request h h', PMF.mem_support_map_iff] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    exact fun a => d (apart_of_suffix (ev_grow _ _ _ _ _ r hr).1 a)
  · obtain ⟨P, e, -⟩ := hostL_other (g := g) (g' := fun z => (Low.law true z).support_nonempty.some) (C' := C') x hx b K T
      ⟨b, fun _ => ⟨none, none⟩, .empty⟩ rfl
    rw [e, PMF.mem_support_map_iff] at hr
    obtain ⟨r, -, rfl⟩ := hr; exact d
theorem room_commit (b : Dealt.State (Sg ρ W)) (gid free) (h : (roomOf b gid free).commit) : commits b.log < W.qC := by
  have e : under (b.log.map (gid, ·)) gid = b.log := by simp [under, List.filter_map, Function.comp_def]
  simp only [roomOf, room, e, decide_eq_true_eq] at h
  refine lt_of_eq_of_lt (List.countP_congr fun x _ => ?_) h
  rcases x with ⟨i, _ | _ | _ | _⟩ <;> rfl
theorem host_le (x) (u : Left ρ W) (t : State ρ W) (F : x.Reply × Left ρ W → ℝ≥0∞) (F' : x.Reply × State ρ W → ℝ≥0∞) (rel : Rel u t)
    (dead : ∀ r u', Dead u' → F (r, u') = 0) (h : ∀ r u' t', Rel u' t' → F (r, u') ≤ F' (r, t')) :
    avg (hostL g C' x u) F ≤ avg (hostR g g' C' x t) F' := by
  obtain ⟨⟨b, K⟩, T⟩ := u
  rcases request_or x with ⟨i, l, free, y, rfl⟩ | hx
  · have eg : t.base.group = b.group := by rw [rel.1]
    have es : t.base.shares = b.shares := by rw [rel.1]
    have el : t.base.log = b.log := by rw [rel.1]
    rcases hg : b.group with _ | G
    · rw [idle (.inl hg)]; simp only [hostR, answer, eg, hg]; exact (avg_pure ..).trans_le ((h _ _ _ rel).trans (Eq.ge (avg_pure ..)))
    rcases hs : b.shares i with _ | ⟨E, k⟩
    · rw [idle (.inr hs)]; simp only [hostR, answer, eg, hg, es, hs]
      exact (avg_pure ..).trans_le ((h _ _ _ rel).trans (Eq.ge (avg_pure ..)))
    obtain ⟨used, spent, fit⟩ := rel.2
    have er : roomOf t.base G.gid free = roomOf b G.gid free := by simp only [roomOf, el]
    rw [hostL_request hg hs, avg_map, hostR_request (eg.trans hg) ((congrFun es i).trans hs), avg_map, er]
    refine (step_le (g' := g') (y := (i, l)) (n := commits t.base.log) fit (el ▸ room_commit b G.gid free) y _ (fun r => ⨅ K', F' ((r.1, r.2.2),
      ⟨{ t.base with log := r.2.2.map (i, ·) ++ t.base.log }, Function.update t.links (i, l) r.2.1, K'⟩))
      (fun a s' d => by exact dead _ _ d) fun a s' r _ _ ⟨e, e', us, sp, fit'⟩ => le_iInf fun K' => ?_).trans ?_
    · rw [← e, ← e']
      exact h _ _ _ ⟨by rw [rel.1], us, sp, fit'⟩
    · rw [← er_step G i E k _ _ y _ t.kept, avg_map]
      exact avg_le_avg _ fun r _ => iInf_le _ r.2
  · obtain ⟨P, e, e', q⟩ := hostL_other (g := g) (g' := g') (C' := C') x hx b K T t rel.1
    rw [e, e', avg_map, avg_map]
    refine avg_le_avg _ fun r hr => h _ _ _ ⟨rfl, ?_⟩
    rw [(q r hr).1]
    exact rel.2
end Rime.Mldsa87.Share.Draw
