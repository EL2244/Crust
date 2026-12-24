import MoulinHelped.Adaptive.Proof.WrapOnStep
/-! # The static adversary drives a run or its shadow -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {a a' γ : OnlineRun G} {p : PostCommit G (Option ReadyBatch)} {s x xs : State G} {c : ℕ} {L : List (Task G)} {h : Held G} {w' : World G} {t : τ}
  {links : Pads G} {opened : List (Party G × Task G × ℕ)} {y₀ : World G × Held G × τ} {ask : Calls G (Response G)}

theorem onK_map {α β : Type} (f : α → β) (q : On τ α) (t : τ) : (f <$> q) t = (q t).map fun r => (f r.1, r.2) := rfl
theorem onK_bind {α β : Type} (q : On τ α) (f : α → On τ β) (t : τ) : (q >>= f) t = (q t).bind fun r => f r.1 r.2 := rfl
theorem onK_pure {α : Type} (a : α) (t : τ) : (pure a : On τ α) t = PMF.pure (a, t) := rfl
theorem static_online (x : OnlineMove G) (w' : World G) (h : Held G) (t : τ) : lawWith (K.static g C) (call (Move.online x) : Calls G _) (w', h, t) =
    (@reply G (Bad.of C) _ _ (K.hooks g C) K.plus x h t).map fun r => (r.1.1, w', r.1.2, r.2) := by
  refine (PMF.bind_pure _).trans ?_
  show PMF.map _ (PMF.map _ (PMF.map _ _)) = _
  exact (PMF.map_comp ..).trans (PMF.map_comp ..)
theorem static_next (n r p) (w' : World G) (h : Held G) (t : τ) :
    lawWith (α := Response G) (K.static g C) (call (Move.online (.next n r p)) : Calls G _) (w', h, t) =
      (@reply G (Bad.of C) _ _ (K.hooks g C) K.plus (.next n r p) h t).map fun r => ((r.1.1 : Response G), w', r.1.2, r.2) := static_online ..
theorem static_sign (n ts msg) (w' : World G) (h : Held G) (t : τ) :
    lawWith (α := Response G) (K.static g C) (call (Move.online (.sign n ts msg)) : Calls G _) (w', h, t) =
      (@reply G (Bad.of C) _ _ (K.hooks g C) K.plus (.sign n ts msg) h t).map fun r => ((r.1.1 : Response G), w', r.1.2, r.2) := static_online ..
section
variable [Bad] (η : Hooks G (On τ)) (add : Entry G → On τ (Entry G)) (n : ℕ) (r : Broadcast G) (p : Private G) (ts : List ℕ) (msg : Bytes)
theorem reply_run : reply η add (.next (4 * n) r p) h = (fun y => (y.1, { h with s := y.2 })) <$> State.answer η (.next n r p) h.s := by
  simp only [reply]; rw [if_pos (by omega), show 4 * n / 4 = n by omega]
theorem reply_release {e : Entry G} (hi : n ∉ h.used) (buf : h.buf[n]? = some e) : reply η add (.next (4 * n + 1) r p) h =
    add (e.rehead r) >>= fun e => (fun y => (y.1, { h with s := y.2, used := n :: h.used })) <$> State.enter η e h.s := by
  simp only [reply]; rw [if_neg (by omega), if_pos (by omega), show (4 * n + 1) / 4 = n by omega, if_neg hi, buf]; rfl
theorem reply_shadow {e : Entry G} {j : Party G} (buf : h.buf[n]? = some e)
    (mem : j ∈ (e.transcript.task.parties ∪ e.transcript.task.receivers) ∩ G.corrupt) : reply η add (.next (4 * Nat.pair n j + 2) r p) h =
    shadow h (State.enter { η with wideMask := fun _ => pure 0 } { e.rehead r with party := j, out := 0 } h.s) (h.ghosts ++ ·) := by
  have hf : ((e.transcript.task.parties ∪ e.transcript.task.receivers) ∩ G.corrupt).toList.find? (·.val = j.val) = some j := by
    rcases hx : ((e.transcript.task.parties ∪ e.transcript.task.receivers) ∩ G.corrupt).toList.find? (·.val = j.val) with _ | x
    · exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 hx _ (mem_toList.2 mem))
    · have := List.find?_some hx
      exact hx.trans (congrArg some (Fin.ext (of_decide_eq_true this)))
  simp only [reply]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (4 * Nat.pair n j + 2) / 4 = Nat.pair n j by omega, Nat.unpair_pair, buf]
  simp only [Option.elim, hf]
theorem reply_ghost (hγ : h.ghosts[n]? = some γ) : reply η add (.next (4 * n + 3) r p) h = shadow h
    (State.answer η (.next h.s.runs.length r p) { h.s with runs := h.s.runs ++ [Held.fitted γ r p] }) fun l => h.ghosts.set n (l.headD γ) := by
  simp only [reply]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (4 * n + 3) / 4 = n by omega, hγ]; rfl
theorem reply_sign : reply η add (.sign (2 * n) ts msg) h = (fun y => (y.1, { h with s := y.2 })) <$> State.answer η (.sign n ts msg) h.s := by
  simp only [reply]; rw [if_pos (by omega), show 2 * n / 2 = n by omega]
theorem reply_wave (hγ : h.ghosts[n]? = some γ) : reply η add (.sign (2 * n + 1) ts msg) h = shadow h
    (State.answer η (.sign h.s.runs.length ts msg) { h.s with runs := h.s.runs ++ [γ] }) fun l => h.ghosts.set n (l.headD γ) ++ l.tail := by
  simp only [reply]; rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega, hγ]; rfl
end
variable (K C) in
/-- Both games give one reply, and the states after the commit point stay related. -/
def Lands (L : List (Task G)) (links : Pads G) (opened : List (Party G × Task G × ℕ)) (w' : World G) (h : Held G) (used : List ℕ) (l : Response G × State G × τ)
    (y : (Response G × State G) × World G × Held G × τ) : Prop :=
  y.1 = (l.1, veilS C l.2.1) ∧ y.2.1 = w' ∧ y.2.2.2 = l.2.2 ∧ K.Inv l.2.2 ∧ Far K C l.2.1 links opened y.2.2.1 ∧ Homes L l.2.1 ∧
    y.2.2.1.buf = h.buf ∧ y.2.2.1.lost = h.lost ∧ y.2.2.1.used = used
variable (g C) in
/-- What the static adversary makes of the answer to its move. -/
def driven (x : State G) (c : ℕ) (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) (Q : PMF (Response G × World G × Held G × τ)) :
    PMF ((Response G × State G) × World G × Held G × τ) :=
  Q.map fun r => (let ρ := if a.party ∈ C then (x.ends g c a p).1 else r.1; (ρ, veilS C (given g x c a p ρ)), r.2)
theorem law_drive : lawWith (K.static g C) (drive g C x c a p ask) y₀ = driven g C x c a p (lawWith (K.static g C) ask y₀) := lawWith_bind ..
theorem veil_party (hc : s.runs[c]? = some a) (e : veilS C x = veilS C s) (hc' : x.runs[c]? = some a') : a'.party = a.party := by
  have er : x.runs.map (veilO C) = s.runs.map (veilO C) := congrArg (·.runs) e
  have ea : veilO C a' = veilO C a := by simpa only [List.getElem?_map, hc, hc', Option.map_some, Option.some.injEq] using congrArg (·[c]?) er
  simpa using congrArg (·.party) ea
theorem drive_out (S : Set K g C) (far : Far K C s links opened h) (homes : Homes L s) (inv : K.Inv t) (hc : s.runs[c]? = some a) (ha : a.party ∉ C)
    (e : veilS C x = veilS C s) (hc' : x.runs[c]? = some a') (free : Free s c) :
    Pair (Lands K C L links opened w' h h.used) ((State.settle (K.hooks g C) c p s t).map fun r => (r.1.1, r.1.2, r.2))
      (driven g C x c a' p ((State.settle (K.hooks g C) (num C s c) p h.s t).map fun r => (r.1.1, w', { h with s := r.1.2 }, r.2))) := by
  rw [driven, settle_kit t s hc, settle_kit t h.s (far.cut.at hc ha)]
  simp only [PMF.map_comp]
  refine Pair.both _ fun r hr => ?_
  have keep (b) (hb : b ∈ s.runs) (hC : b.party ∈ C) := lift_in (p := p) (v := r.1) S homes (List.mem_of_getElem? hc) hb hC
  obtain ⟨o1, o2, o3, o4⟩ := after_out (g := g) far.cut keep hc ha
  have hp : a'.party ∉ C := veil_party hc e hc' ▸ ha
  refine ⟨?_, rfl, rfl, lawOf_inv S inv _ _ r hr, ⟨o2.runs, o2.tags, o2.stored, o2.sessions, ⟨o3.trans far.spent.1, far.spent.2⟩, ?_,
      after_side (s := h.s) ▸ far.fast.after hc free⟩,
    after_homes homes hc, rfl, rfl, rfl⟩
  · simp only [Function.comp, if_neg hp, o1, (after_veil keep hc e hc').1]
  · simp only [Function.comp, o4]; exact far.ghosts
theorem drive_in (S : Set K g C) (cut : Cut C s h.s) (sp : h.s.attemptsSpent = spent C opened ∧ spent C opened ≤ G.maxAttempts) (homes : Homes L s)
    (inv : K.Inv t) (hc : s.runs[c]? = some a) (ha : a.party ∈ C) (e : veilS C x = veilS C s) (hc' : x.runs[c]? = some a')
    (side : Sides K C s links h.s.fast) (free : Free s c) {ext : List (OnlineRun G)} {k : ℕ} (hx : xs.runs = h.s.runs ++ ext) (hk : ext[k]? = some γ) (mid : Mid a γ)
    {put : List (OnlineRun G) → List (OnlineRun G)}
    (hput : ∀ (f : OnlineRun G → OnlineRun G) a₂ γ₂, (∀ b γ, Ghost b γ → Ghost b (f γ)) → Ghost a₂ γ₂ →
      List.Forall₂ Ghost ((s.runs.filter (·.party ∈ C)).set (gnum C s c) a₂) (put ((ext.map f).set k γ₂))) :
    Pair (Lands K C L links opened w' h h.used) ((State.settle (K.hooks g C) c p s t).map fun r => (r.1.1, r.1.2, r.2))
      (driven g C x c a' p ((shadow h (State.settle (K.hooks g C) (h.s.runs.length + k) p xs) put t).map fun r => (r.1.1, w', r.1.2, r.2))) := by
  have hγ : xs.runs[h.s.runs.length + k]? = some γ := by rw [hx, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, hk]
  rw [driven, shadow, onK_map, settle_kit t s hc, settle_kit t xs hγ, mid.same.2.1, mid.same.2.2]
  simp only [PMF.map_comp]
  refine Pair.both _ fun r hr => ?_
  have keep (b) (hb : b ∈ s.runs) (hC : b.party ∈ C) := lift_in (p := p) (v := r.1) S homes (List.mem_of_getElem? hc) hb hC
  obtain ⟨o2, o3, o4⟩ := after_in (g := g) (k := k) cut keep hc ha mid.same.2.1 mid.same.2.2 hx
  have hp : a'.party ∈ C := veil_party hc e hc' ▸ ha
  refine ⟨?_, rfl, rfl, lawOf_inv S inv _ _ r hr, ⟨o2.runs, o2.tags, o2.stored, o2.sessions, sp, ?_, side.after hc free⟩, after_homes homes hc, rfl, rfl, rfl⟩
  · simp only [Function.comp, if_pos hp, (after_veil keep hc e hc').2 ha, (after_veil keep hc e hc').1]
  · simp only [Function.comp, o3, o4]
    exact hput _ _ _ (fun _ _ => Ghost.lifted) mid.fin

theorem mem_spoil {tags : List (Tag G)} {r : Broadcast G} {p : Private G} {j : Party G} {f b} (h : a.log.head? = some (f, b)) :
    j ∈ (spoil C F a tags r p).spoiled ↔ j ∈ p.spoiled ∨ (j ∈ C ∧ j ∉ F) ∧
      ∀ y ∈ tags, ¬ (y.1 = j ∧ y.2.1 = a.transcript ∧ y.2.2 a.party = (if f.spread then p.received false else r.list) j) := by
  refine mem_union.trans (or_congr_right (mem_filter.trans (and_congr mem_sdiff ?_)))
  rw [h]; rfl
/-- The tests on a reply in the static game, with the failing tags of C spoiled, are those of the game with falls. -/
theorem take_spoil (s : F ⊆ C) (a : OnlineRun G) (tags : List (Tag G)) (r : Broadcast G) (p : Private G) :
    @Run.take (Bad.of C) G _ _ _ _ _ a (tags.filter (·.1 ∉ C)) (fun _ => False) r (spoil C F a tags r p) =
      @Run.take (Bad.of F) G _ _ _ _ _ a tags (fun _ => False) r p := by
  have e : (spoil C F a tags r p).received = p.received := rfl
  unfold Run.take
  rcases a.wait with _ | k
  · rfl
  rcases h : a.log.head? with _ | ⟨f, b⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, corrupt_of, false_or, e]
  congr 4
  ext j
  rw [mem_filter, mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [mem_spoil h, List.mem_filter, decide_eq_true_eq, or_assoc]
  refine or_congr_right ?_
  by_cases hj : j ∈ C
  · simp only [hj, true_and, not_true, false_and, or_false]
  · have hF : j ∉ F := fun h => hj (s h)
    simp only [hj, hF, false_and, false_or, not_false_iff, true_and]
    exact ⟨fun h y hy e => h y ⟨hy, e.1 ▸ hj⟩ e, fun h y hy => h y hy.1⟩
/-- A reply that a run takes is taken by its shadow. -/
theorem take_ghost [Bad] {tags : List (Tag G)} {r : Broadcast G} {p : Private G} {q} (e₁ : γ.party = a.party) (e₂ : γ.transcript = a.transcript)
    (e₃ : γ.wait = a.wait) (e₄ : γ.log.head?.map (·.1) = a.log.head?.map (·.1)) (h : a.take tags (fun _ => False) r p = some (.inr q)) :
    (Held.fitted γ r p).take tags (fun _ => False) r p = some (.inr q) := by
  obtain ⟨j, d, o, l, w, x⟩ := γ
  obtain ⟨j', d', o', l', w', x'⟩ := a
  cases e₁; cases e₂; cases e₃
  unfold Run.take Held.fitted at *
  rcases w with _ | k
  · cases h
  rcases l' with _ | ⟨⟨f, b⟩, l'⟩
  · cases h
  rcases l with _ | ⟨⟨f', b'⟩, l⟩
  · cases e₄
  cases e₄
  simp only [Option.bind_eq_bind, Option.bind_some, List.head?_cons, List.modifyHead_cons, ne_eq, not_true, and_false, if_false] at h ⊢
  split_ifs at h with h1 h2 h3 <;> first | exact h | cases h | simpa only [h1, if_true, if_false, Bool.false_eq_true] using h
theorem take_veil [Bad] (tags : List (Tag G)) (r : Broadcast G) (p : Private G) :
    (veilO C a).take tags (fun _ => False) r p = a.take tags (fun _ => False) r p := by
  unfold veilO; split_ifs <;> rfl
theorem spoil_veil (tags : List (Tag G)) (r : Broadcast G) (p : Private G) : spoil C F (veilO C a) tags r p = spoil C F a tags r p := by
  unfold veilO; split_ifs <;> rfl
theorem num_veil : num C (veilS C s) c = num C s c ∧ gnum C (veilS C s) c = gnum C s c := by
  simp only [num, gnum, veilS, ← List.map_take, List.countP_map, Function.comp_def, veilO_who, and_self]
theorem take_wait [Bad] {tags : List (Tag G)} {r : Broadcast G} {p : Private G} {y} (h : a.take tags (fun _ => False) r p = some y) : a.wait.isSome := by
  unfold Run.take at h
  rcases e : a.wait with _ | k
  · rw [e] at h; cases h
  · rfl
end MoulinHelped.Adaptive.Wrap
