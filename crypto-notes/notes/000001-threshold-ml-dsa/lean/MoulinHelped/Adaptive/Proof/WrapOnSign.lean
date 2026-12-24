import MoulinHelped.Adaptive.Proof.WrapOnNext
/-! # The opening of a signing session -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {a a' b γ : OnlineRun G} {s : State G} {c : ℕ} {L : List (Task G)} {h : Held G} {w' : World G} {t : τ}
  {links : Pads G} {opened : List (Party G × Task G × ℕ)} {ts : List ℕ} {msg : Bytes} {z : Stand G} {pool : ReadyBatch}

theorem Pair.remap {α α' β γ δ : Type} {R : α' → β → Prop} {S : γ → δ → Prop} {p : PMF α} {q : PMF β} {φ : α → α'} {f : α → γ} {f' : β → δ}
    (h : Pair R (p.map φ) q) (e : ∀ a b, R (φ a) b → S (f a) (f' b)) : Pair S (p.map f) (q.map f') := by
  have : Pair (fun a b => R (φ a) b) p q := by
    have := ((Pair.refl p).map_right (S := fun a x => x = φ a) (f := φ) fun a b e => by rw [e])
    constructor
    · intro F F' l
      refine (this.1 F (fun x => ⨅ b, ⨅ _ : R x b, F' b) fun a x e => le_iInf₂ fun b r => l a b (by cases e; exact r)).trans (h.1 _ _ fun x b r => iInf₂_le b r)
    · intro F F' l
      refine (h.2 (fun x => ⨆ b, ⨆ _ : R x b, F' b) F' fun x b r => le_iSup₂ (f := fun b (_ : R x b) => F' b) b r).trans
        (this.2 F _ fun a x e => iSup₂_le fun b r => l a b (by cases e; exact r))
  exact this.map e
theorem not_spends {j : Party G} (hj : j ∈ C) (d : Task G) : ¬ spends C d j := fun e => by
  have := mem_of_min e
  rw [corrupt_of] at this
  exact (mem_sdiff.1 this).2 hj
theorem spent_add (j : Party G) (d : Task G) (n : ℕ) : spent C (opened ++ [(j, d, n)]) = spent C opened + if spends C d j then n else 0 := by
  by_cases e : spends C d j <;> simp [spent, List.filter_append, e]
/-- The state in which the new run stands last. -/
abbrev waved (s : State G) (c : ℕ) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) : State G :=
  (s.put c (a.left pool ts)).add (a.wave ts msg)
theorem open_eq (η : Hooks G (On τ)) (hc : s.runs[c]? = some a) : State.open η c ts msg s = a.result.join.elim (pure ((.quiet, []), s)) fun pool =>
    if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, pool.image n ≠ none then (fun y => ((y.1, [(a.party, a.transcript.task, ts.length)]), y.2)) <$>
      State.settle η s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (waved s c a pool ts msg)
    else pure ((.quiet, []), s) := by
  simp only [State.open, hc]
  rcases a.result with _ | _ | pool <;> rfl
theorem veil_waved : veilS C (waved s c a pool ts msg) = waved (veilS C s) c (veilO C a) pool ts msg := by
  have e₁ : veilO C (a.left pool ts) = (veilO C a).left pool ts := by unfold veilO OnlineRun.left; split_ifs <;> rfl
  have e₂ : veilO C (a.wave ts msg) = (veilO C a).wave ts msg := by unfold veilO OnlineRun.wave; split_ifs <;> rfl
  simp only [veilS, State.put, State.add, List.map_set, List.map_append, List.map_cons, List.map_nil, e₁, e₂]
theorem put_length : (s.put c b).runs.length = s.runs.length := List.length_set
theorem signB_eq (hc : z.s.runs[c]? = some a) : signB g C (veil C z) c ts msg = a.result.join.elim (pure (some (.quiet, veil C z))) fun pool =>
    if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, pool.image n ≠ none then
      let o := z.opened ++ [(a.party, a.transcript.task, ts.length)]
      if G.maxAttempts < spent C o then pure none else (fun y => some (y.1, { veil C z with s := y.2, opened := o })) <$>
        drive g C (veilS C (waved z.s c a pool ts msg)) z.s.runs.length ((veilO C a).wave ts msg)
          ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
          (call (Move.online (.sign (if a.party ∈ C then 2 * gnum C z.s c + 1 else 2 * num C z.s c) ts msg)))
    else pure (some (.quiet, veil C z)) := by
  have ev : (veil C z).s.runs[c]? = some (veilO C a) := List.getElem?_map.trans (congrArg _ hc)
  rw [signB, ev, ← (num_veil (C := C) (s := z.s)).1, ← (num_veil (C := C) (s := z.s)).2, ← veil_length (C := C) (s := z.s)]
  simp only [veil_waved, Option.elim_some]
  obtain ⟨o, e⟩ := veilO_form (C := C) (b := a)
  rw [e]
  rfl
variable (K C) in
def Signs (L : List (Task G)) (z : Stand G) (w' : World G) (h : Held G) (l : ((Response G × List (Party G × Task G × ℕ)) × State G) × τ)
    (y : Option (Response G × Stand G) × World G × Held G × τ) : Prop :=
  (y.1 = none ∧ G.maxAttempts < spent C (z.opened ++ l.1.1.2)) ∨ ∃ x, y.1 = some (l.1.1.1, { veil C z with s := x, opened := z.opened ++ l.1.1.2 }) ∧
    Lands K C L z.links (z.opened ++ l.1.1.2) w' h h.used (l.1.1.1, l.1.2, l.2) ((l.1.1.1, x), y.2)
theorem sign_pair (S : Set K g C) (far : Far K C z.s z.links z.opened h) (homes : Homes L z.s) (inv : K.Inv t) :
    Pair (Signs K C L z w' h) (State.open (K.hooks g C) c ts msg z.s t) (lawWith (K.static g C) (signB g C (veil C z) c ts msg) (w', h, t)) := by
  have quiet : Pair (Signs K C L z w' h) (PMF.pure (((.quiet, []), z.s), t)) (PMF.pure (some (.quiet, veil C z), w', h, t)) :=
    Pair.pure (.inr ⟨veilS C z.s, by simp only [List.append_nil]; rfl, lands_same (by simpa only [List.append_nil] using far) homes inv _⟩)
  rcases hc : z.s.runs[c]? with _ | a
  · have ev : (veil C z).s.runs[c]? = none := List.getElem?_map.trans (congrArg _ hc)
    simp only [State.open, signB, hc, ev]
    exact quiet
  rw [open_eq _ hc, signB_eq hc]
  rcases hr : a.result.join with _ | pool
  · exact quiet
  have res : a.result = some (some pool) := Option.join_eq_some_iff.1 hr
  simp only [Option.elim_some]
  by_cases ok : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, pool.image n ≠ none
  swap
  · rw [if_neg ok, if_neg ok]; exact quiet
  rw [if_pos ok, if_pos ok, onK_map]
  by_cases cap : G.maxAttempts < spent C (z.opened ++ [(a.party, a.transcript.task, ts.length)])
  · rw [if_pos cap]
    refine Pair.all fun l hl y hy => .inl ⟨?_, ?_⟩
    · rw [(PMF.mem_support_pure_iff _ _).1 hy]
    · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
      exact cap
  rw [if_neg cap, lawWith_map, law_drive]
  have hm := homes a (List.mem_of_getElem? hc)
  have homes' : Homes L (waved z.s c a pool ts msg) := (homes.put (b := a.left pool ts) hm).add hm
  have get : (waved z.s c a pool ts msg).runs[z.s.runs.length]? = some (a.wave ts msg) := put_length (s := z.s) ▸ get_add ..
  have get' : (veilS C (waved z.s c a pool ts msg)).runs[z.s.runs.length]? = some ((veilO C a).wave ts msg) := by
    rw [veil_waved, ← veil_length (C := C)]; exact put_length (s := veilS C z.s) ▸ get_add ..
  have nums := num_add (C := C) (s := z.s.put c (a.left pool ts)) (a := a.wave ts msg)
  rw [put_length] at nums
  refine Pair.remap (R := Lands K C L z.links (z.opened ++ [(a.party, a.transcript.task, ts.length)]) w' h h.used) (φ := fun r => (r.1.1, r.1.2, r.2)) ?_
    fun l y r => .inr ⟨y.1.2, by rw [r.1], by rw [r.1], r.2⟩
  rw [spent_add] at cap
  have free := far.fast.free_wait hc (.inr (by rw [res]; nofun))
  have side : Sides K C (waved z.s c a pool ts msg) z.links h.s.fast := (far.fast.put (b := a.left pool ts) hc rfl free).add
  have free' : Free (waved z.s c a pool ts msg) z.s.runs.length := far.fast.free_end
  by_cases ha : a.party ∈ C
  · obtain ⟨γ, hγ, gh⟩ := far.ghost hc ha
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gh.same (.inr (by rw [hr]; rfl))
    have idle : ¬ a.wait.isSome := fun e => by rw [gh.once e] at res; cases res
    have cut := far.cut.put_in (b := a.left pool ts) hc ha ha
    rw [if_pos ha, static_sign, @reply_wave _ _ _ _ (Bad.of C) _ _ _ _ _ hγ, @answer_wave (Bad.of C)]
    simp only [List.getElem?_concat_length, g5, res]
    rw [if_pos ⟨ok.1, ok.2.1, ok.2.2, by
      simp only [State.spent, g1, if_neg (not_spends ha _), far.spent.1]; exact far.spent.2⟩, g1, g2, List.length_append]
    refine drive_in (s := waved z.s c a pool ts msg) (a := a.wave ts msg) (k := 1) (ext := [γ.left pool ts, γ.wave ts msg]) S
      ⟨by simpa [State.add, OnlineRun.wave, ha] using cut.runs, cut.tags, cut.stored, cut.sessions⟩
      (by rw [spent_add, if_neg (not_spends ha _)]; exact far.spent) homes' inv get ha veilS_idem get' side free' ?_ rfl
      ⟨⟨g1, congrArg (fun d : Transcript G => (⟨d.task, { request := (ts, msg) } :: d.past⟩ : Transcript G)) g2, g3⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      fun f a₂ γ₂ hf gh₂ => ?_
    · simp [State.waved]
    · have : (waved z.s c a pool ts msg).runs.filter (·.party ∈ C) =
          (z.s.put c (a.left pool ts)).runs.filter (·.party ∈ C) ++ [a.wave ts msg] := by simp [State.add, OnlineRun.wave, ha]
      rw [this, nums.2, List.set_append_right _ _ le_rfl, Nat.sub_self, filter_put (b := a.left pool ts) hc ha ha]
      exact List.rel_append (forall₂_set far.ghosts _ (hf (a.left pool ts) (γ.left pool ts) ⟨fun e => (idle e).elim, fun _ => ⟨g1, g2, g3, g4, rfl, g6⟩⟩)) (.cons gh₂ .nil)
  · rw [if_neg ha, static_sign, @reply_sign _ _ _ (Bad.of C), @answer_wave (Bad.of C), far.cut.at hc ha]
    simp only [res]
    rw [if_pos ⟨ok.1, ok.2.1, ok.2.2, by simp only [State.spent, far.spent.1]; exact not_lt.1 cap⟩, onK_map, PMF.map_comp]
    have put := far.put_out (b := a.left pool ts) hc ha rfl free
    have far' : Far K C (waved z.s c a pool ts msg) z.links (z.opened ++ [(a.party, a.transcript.task, ts.length)])
        { h with s := @State.waved (Bad.of C) G h.s (num C z.s c) a pool ts msg } :=
      ⟨by simpa [State.add, State.waved, State.put, OnlineRun.wave, ha] using put.runs, far.tags, far.stored, far.sessions,
        by rw [spent_add]; exact ⟨by simp only [State.waved, State.spent, far.spent.1], not_lt.1 cap⟩,
        by simpa [State.add, OnlineRun.wave, ha] using put.ghosts, side⟩
    have := drive_out (p := (fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (w' := w') S far' homes' inv get ha veilS_idem get' free'
    rw [nums.1, ← put.runs, put_length] at this
    exact this
end MoulinHelped.Adaptive.Wrap
