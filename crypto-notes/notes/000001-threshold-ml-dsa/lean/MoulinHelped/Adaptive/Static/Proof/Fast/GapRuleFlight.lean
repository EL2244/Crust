-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapRuleFlight`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapRuleCall
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyFacts
import MoulinHelped.Adaptive.Static.Proof.Simulation.Lin
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {s s' : State G} {cs : List (Crowd G)} {C : Crowd G} {key : KeyInfo} {a a' : OnlineRun G} {c no : ℕ}
  {j : Party G} {z : Bool}

theorem called_side {β : Type} (s : State G) (a : OnlineRun G) (p : PostCommit G β) : (s.called g a p).fast = s.fast := by
  unfold State.called
  generalize p.asks g = l
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => exact (ih _).trans (by cases x <;> rfl)
def owns (l : List (OnlineRun G)) : List (Party G × ℕ × OutputShares) := l.map fun b => (b.party, b.own)
theorem held_owns (s : State G) (no : ℕ) (j : Party G) :
    s.sharesOf no j = ((owns s.runs).find? fun b => b.1 = j ∧ b.2.1 = no).elim 0 (·.2.2) := by
  rw [State.sharesOf, owns, List.find?_map]
  show _ = (Option.map _ (s.runs.find? fun b => b.party = j ∧ b.own.1 = no)).elim _ _
  cases s.runs.find? fun b => b.party = j ∧ b.own.1 = no <;> rfl
theorem owns_set {l : List (OnlineRun G)} (h : l[c]? = some a) (e : a'.party = a.party) (e' : a'.own = a.own) : owns (l.set c a') = owns l := by
  rw [owns, List.map_set, e, e']
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact (congrArg _ (List.getElem_map (f := fun b : OnlineRun G => (b.party, b.own)) (h := by simpa using lt)).symm).trans
    (List.set_getElem_self _)
theorem mem_set_or {l : List (OnlineRun G)} (h : l[c]? = some a) {b : OnlineRun G} (hb : b ∈ l) (a' : OnlineRun G) : b = a ∨ b ∈ l.set c a' := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  by_cases e : c = n
  · exact .inl (Option.some.inj ((e ▸ hn).symm.trans h))
  · exact .inr (List.mem_of_getElem? ((List.getElem?_set_ne e).trans hn))
theorem set_has {l : List (OnlineRun G)} (h : l[c]? = some a) (a' : OnlineRun G) : a' ∈ l.set c a' :=
  List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1)
theorem alike_own (F : s.Fine g C a) (p : C.Past a) : Alike a.own.2 (armed g C a.party) := fun x hx _ => by
  obtain ⟨u, hu⟩ := F.own
  rw [hu, Crowd.owns, if_pos p, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]; rfl
theorem short_congr {t : Task G} {p p' : ReadyBatch} {ts : List ℕ} {m : Bytes} (key : p.key = p'.key) (A : p.A = p'.A)
    (e : p.maskedKey = p'.maskedKey) (hon : p.on ts = p'.on ts) : fastSigning t j p ts m = fastSigning t j p' ts m := by
  have : shortGv t j p ts = shortGv t j p' ts := by
    funext mu z; unfold shortGv tildes; rw [A, e, hon]
  rw [short_eq, short_eq, key, A, hon, this]
theorem flying_inl {x : Vals} {p : PostCommit G Unit} {F : Flying G} (h : (flying g c a x p s).getLeft? = some F) :
    ∃ f k, p.head g = .send f k ∧ F = ⟨c, a, f, k, x, s.called g a p⟩ := by
  unfold flying at h
  split at h
  · exact ⟨_, _, ‹_›, (Option.some.inj h).symm⟩
  · cases h

variable (T : s.Tidy g cs) (S : s.Shorts g cs)
include T in
theorem flies_brief (h : s.runs[c]? = some a) {pool ts msg x F} (hk : a.result = some (some pool)) (o : s.Opens a pool ts)
    (kp : a.party ∈ a.transcript.task.signers)
    (hF : (flying g s.runs.length (a.short ts msg) x (fastSigning a.transcript.task a.party pool ts msg) (s.briefed c a pool ts msg)).getLeft? = some F) :
    ∃ C ∈ cs[F.a.own.1]?, ∃ key, Flies g s C key F := by
  have ha := List.mem_of_getElem? h
  obtain ⟨C, hC, Fa⟩ := T.runs a ha
  have na := (T.no_eq hC).symm
  obtain ⟨re, h2, -, S, key, K, ht, e1, e2, e3, im, new⟩ := Fa.kept pool hk
  have u := Fa.under.1
  have u' : C.Under (a.short ts msg).transcript := u.cons _
  have a3 : C.at (a.short ts msg).transcript = 3 := (u.at_cons _).trans (by rw [h2])
  have r3 : C.rep (a.short ts msg).transcript 3 = { request := (ts, msg), fast := true } := by
    have := u.rep_cons { request := (ts, msg), fast := true }; rwa [h2] at this
  have tsE : C.ts (a.short ts msg).transcript = ts := by rw [Crowd.ts, r3]
  have hb : C.t matches .batch .. := by rw [ht]
  have imE (τ) (m : τ ∈ ts) : pool.image τ = (C.pool g key).image τ := (im τ).resolve_left (o.2.2.1 τ m)
  have st : fastSigning a.transcript.task a.party pool ts msg = C.brief g a.party (a.short ts msg).transcript key := by
    unfold Crowd.brief
    rw [a3, tsE, Crowd.msg, r3, u.t]
    exact short_congr e1 e2 e3 (funext fun τ => by unfold ReadyBatch.on; split_ifs with m; exacts [by rw [imE τ m], rfl])
  obtain ⟨f, k, hd, rfl⟩ := flying_inl hF
  rw [st] at hd
  obtain rfl := (Crowd.brief_fly hd).1
  have sh : C.Short (a.short ts msg).transcript := ⟨⟨hb, a3.ge⟩, by rw [r3]⟩
  have runs := called_runs g (s.briefed c a pool ts msg) (a.short ts msg) (fastSigning a.transcript.task a.party pool ts msg)
  have side := called_side (g := g) (s.briefed c a pool ts msg) (a.short ts msg) (fastSigning a.transcript.task a.party pool ts msg)
  refine ⟨C, hC, key, ⟨S, K, ht⟩, na, ⟨u', fun _ => tsE.symm ▸ ⟨o.1, o.2.1, fun τ m c => o.2.2.1 τ m ?_⟩,
    mem_sdiff.2 ⟨u.t ▸ kp, (mem_sdiff.1 Fa.under.2.1).2⟩⟩, ⟨sh, S, key, K, ht, hd⟩, rfl, alike_own (a := a) Fa (.inr ⟨pool, hk⟩),
    runs ▸ briefed_get .., ⟨by rw [side]; rfl, by rw [side]; rfl⟩, fun j => ⟨?_, ?_⟩, ⟨a, ha, rfl, na, pool, hk⟩, fun b hb => ?_,
    .inl ⟨a3, fun b hb e nb w τ m m' => o.2.2.1 τ (tsE ▸ m') (new b hb e (nb.trans na.symm) w τ m)⟩⟩
  · rw [imE τ m]; show (C.told τ).map _ = none; rw [c]; rfl
  · rw [held_owns, held_owns, runs]
    show ((owns (_ ++ [_])).find? _).elim _ _ = _
    rw [owns, List.map_append, List.find?_append, ← owns, owns_set (a' := a.left pool ts) h rfl rfl]
    cases e : (owns s.runs).find? fun b => b.1 = j ∧ b.2.1 = C.no with
    | some y => rfl
    | none =>
      have := List.find?_eq_none.1 e (a.party, a.own) (List.mem_map_of_mem ha)
      rw [Option.none_or, List.map_singleton, List.find?_cons_of_neg (by exact this)]; rfl
  · unfold Armed
    rw [runs]
    refine ⟨fun ⟨b, hb, e, nb, p, kb⟩ => ?_, fun ⟨b, hb, e, nb, p, kb⟩ => ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_or_eq_of_mem_set hb with hb | rfl
        exacts [⟨b, hb, e, nb, p, kb⟩, ⟨a, ha, e, nb, pool, hk⟩]
      · obtain rfl := List.mem_singleton.1 hb; cases kb
    · rcases mem_set_or h hb (a.left pool ts) with rfl | hb
      exacts [⟨_, List.mem_append_left _ (set_has h _), e, nb, _, rfl⟩, ⟨b, List.mem_append_left _ hb, e, nb, p, kb⟩]
  · rw [runs]
    rcases mem_set_or h hb (a.left pool ts) with rfl | hb
    exacts [⟨_, List.mem_append_left _ (set_has h _), rfl, rfl, .refl _, fun _ => id⟩,
      ⟨b, List.mem_append_left _ hb, rfl, rfl, .refl _, fun _ => id⟩]
theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; obtain rfl := Option.some.inj h; obtain rfl := eq_of_beq e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)
include T S in
theorem flies_onward (h : s.runs[c]? = some a) {k r x F} (hk : s.fast.waits.lookup c = some k)
    (hF : (flying g c (a.on r) x (k r 0) (s.onward c a r)).getLeft? = some F) : ∃ C ∈ cs[F.a.own.1]?, ∃ key, Flies g s C key F := by
  have ha := List.mem_of_getElem? h
  obtain ⟨a₁, h₁, C, hC, ⟨sh, S₀, key, K, ht, hd₀⟩, mk⟩ := S.waits c k (mem_of_lookup hk)
  obtain rfl : a = a₁ := Option.some.inj (h.symm.trans h₁)
  have na := (T.no_eq hC).symm
  have Fa := T.fine (T.at_no hC) ha na
  have u := Fa.under.1
  obtain ⟨f, k', hd, rfl⟩ := flying_inl hF
  rw [Crowd.brief_next u hd₀ r 0] at hd
  obtain ⟨rfl, -, h6, -⟩ := Crowd.brief_fly hd
  rw [u.at_cons] at h6
  have sr := S.runs a ha C hC sh
  have runs := called_runs g (s.onward c a r) (a.on r) (k r 0)
  have side := called_side (g := g) (s.onward c a r) (a.on r) (k r 0)
  refine ⟨C, hC, key, ⟨S₀, K, ht⟩, na, ⟨u.cons r, fun _ => ?_, mem_sdiff.2 ⟨sr.2.2.1, (mem_sdiff.1 Fa.under.2.1).2⟩⟩,
    ⟨sh.of_pre (a.transcript.pre_cons r), S₀, key, K, ht, hd⟩, rfl, alike_own (a := a) Fa (.inl sh.1), runs ▸ onward_get h r,
    ⟨by rw [side]; rfl, by rw [side]; rfl⟩, fun j => ⟨?_, ?_⟩, T.ready_of (a := a) (T.at_no hC) ha na (.inl sh.1), fun b hb => ?_,
    .inr ⟨a, r, h, rfl, sh, mk (by omega)⟩⟩
  · exact Crowd.ts_pre (a.transcript.pre_cons r) sh.1.2 ▸ Fa.under.2.2 sh.1
  · rw [held_owns, held_owns, runs]
    exact congrArg (fun l : List (Party G × ℕ × OutputShares) => (l.find? fun b => b.1 = j ∧ b.2.1 = C.no).elim 0 (·.2.2))
      (owns_set (a' := a.on r) h rfl rfl)
  · unfold Armed
    rw [runs]
    refine ⟨fun ⟨b, hb, e, nb, p, kb⟩ => ?_, fun ⟨b, hb, e, nb, p, kb⟩ => ?_⟩
    · rcases List.mem_or_eq_of_mem_set hb with hb | rfl
      exacts [⟨b, hb, e, nb, p, kb⟩, ⟨a, ha, e, nb, p, kb⟩]
    · rcases mem_set_or h hb (a.on r) with rfl | hb
      exacts [⟨_, set_has h _, e, nb, p, kb⟩, ⟨b, hb, e, nb, p, kb⟩]
  · rw [runs]
    rcases mem_set_or h hb (a.on r) with rfl | hb
    exacts [⟨_, set_has h _, rfl, rfl, b.transcript.pre_cons r, fun _ _ => sh.1⟩, ⟨b, hb, rfl, rfl, .refl _, fun _ => id⟩]
theorem flights : Flights := by
  intro G g w s ds y F _ W hF
  cases y with
  | fastSign c ts msg x =>
    simp only [flightOf, briefOf] at hF
    split at hF
    · split at hF
      · split_ifs at hF with o
        · exact flies_brief W.tidy ‹_› ‹_› o.1 o.2 hF
        · cases hF
      · cases hF
    · cases hF
  | fastNext c r x =>
    simp only [flightOf, onwardOf] at hF
    split at hF
    · exact flies_onward W.tidy W.shorts ‹_› ‹_› hF
    · cases hF
  | _ => cases hF

include T in
theorem held_armed (hC : cs[C.no]? = some C) (h : Armed s C.no j) : Alike (s.sharesOf C.no j) (armed g C j) := by
  obtain ⟨x, hx, ex, nx, q, k⟩ := h
  obtain ⟨b, hb, rfl, nb, e⟩ := held_eq ⟨x, hx, ex, nx⟩
  refine e ▸ alike_own (T.fine hC hb nb) (by_contra fun np => ?_)
  have := ((T.fine hC hx nx).kept q k).2.1
  obtain rfl := T.run_eq hC hx hb ex nx nb (.inl ⟨fun w => by have := w.2; omega, fun w => np (.inl w)⟩)
  exact np (.inr ⟨q, k⟩)
include T in
theorem held_points (hC : cs[C.no]? = some C) {i : Party G} (h : Armed s C.no i) :
    ∀ j ∈ C.t.parties \ G.corrupt, ∀ x, x ≠ .wideMask → x ≠ .part → s.sharesOf C.no j x = C.E j x := fun j hj x h1 h2 => by
  obtain ⟨b, hb, -, nb, p, k⟩ := h
  obtain ⟨-, -, -, S, key, K, ht, -⟩ := (T.fine hC hb nb).kept p k
  exact T.held_alike hC (T.all_entered hC (by rw [ht]) hb nb (.inr ⟨p, k⟩) j hj) x h1 h2

variable {F : Flying G} (hC : cs[C.no]? = some C) (L : Flies g s C key F) (ex : s.fast.extra = 0)
include T hC L ex
theorem Flies.totals {x : Output} (h1 : x ≠ .wideMask) (h2 : x ≠ .part) : F.s.secrets F.a x = C.tot x := by
  rw [State.secrets, L.under.1.t, L.no, L.side.2, ex, Pi.add_apply, Pi.zero_apply, Pi.zero_apply, add_zero, Crowd.tot]
  exact total_congr fun j hj => by rw [(L.held j).1]; exact held_points T hC L.armed j hj x h1 h2
theorem Flies.canon : Canon g z C key (F.call z) := by
  obtain ⟨sh, S, key', K, ht, hd⟩ := L.forms
  refine ⟨L.batch, L.no, L.under, ⟨sh, (Crowd.brief_fly hd).2.2.1⟩, ⟨congrArg (·.holds) L.sent, congrArg (·.shown) L.sent, congrArg (·.step) L.sent⟩, ?_, ?_, ?_⟩
  · show (F.f.body (additiveShares F.a.transcript.task F.a.party F.a.own.2)).sum = _
    rw [L.sent, L.under.1.t]; exact sum_alike (L.own.shares _ _)
  · exact funext₂ fun τ n => congrArg (fun v : Vals => (v (1 + n)).1) (L.totals T hC ex nofun nofun)
  · show (if z then (F.f.body _).sum else 0) = _
    rw [L.sent]
    refine if_congr Iff.rfl (sum_alike fun x h1 _ => ?_) rfl
    by_cases e : x = .part
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, L.totals T hC ex h1 e]
theorem Flies.all (h : ∀ j ∈ C.t.signers \ G.corrupt, Armed s C.no j) : (F.call z).all =
    ∑ j ∈ C.t.signers \ G.corrupt, ((C.briefSent g F.a.party F.a.transcript key).body (additiveShares C.t j (Gap.armed g C j))).sum := by
  show ∑ j ∈ F.a.transcript.task.signers \ G.corrupt, (F.f.body (additiveShares F.a.transcript.task j (F.s.sharesOf F.a.own.1 j + _ • F.s.fast.extra F.a.own.1))).sum = _
  rw [L.sent, L.under.1.t, L.no, L.side.2, ex]
  refine sum_congr rfl fun j hj => sum_alike (Alike.shares _ _ ?_)
  rw [Pi.zero_apply, smul_zero, add_zero, (L.held j).1]
  exact held_armed T hC (h j hj)
end MoulinHelped.Adaptive.Gap
