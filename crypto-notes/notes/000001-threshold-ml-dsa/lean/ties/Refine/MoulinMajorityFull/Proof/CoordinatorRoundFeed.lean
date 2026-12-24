import Refine.MoulinMajorityFull.Proof.CoordinatorRoundForms
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Lifted
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch)
open MoulinMajority.Linking MoulinMajority.Linking.Keep
variable {G : Setup} {α β γ δ : Type} {X : Tables} {log : List Point} {t : MoulinMajority.Task G} {b : Board G} {j : Party G}
  {Q : List Point → α → β → Prop} {q : ByteBlame.Coordinator G β}

theorem ofModel_split (p : Mo γ) (f : γ → Mo δ) : (ofModel (p >>= f) : Host G δ) = ofModel p >>= fun a => ofModel (f a) := by
  funext s
  have e := ofModel_bind (G := G) (p >>= f) pure s
  rw [bind_pure] at e
  refine e.trans (Eq.trans ?_ (ofModel_bind p _ s).symm)
  refine (congrArg (Prog.bind · _) (Orc.play_bind p.run _)).trans ((LawfulMonad.bind_assoc (m := Play G) _ _ _).trans ?_)
  refine congrArg _ (funext fun y => ?_)
  cases y with
  | none => rfl
  | some a =>
    have e := ofModel_bind (G := G) (f a) pure s
    rw [bind_pure] at e
    exact e.symm
theorem call_then {p : Mo γ} {f : γ → Mo δ} {k : δ → Host G α} {l c} (h : Runs X p.run l (some c))
    (u : Trk X (l ++ log) (ofModel (f c) >>= k) q Q) : Trk X log (ofModel (p >>= f) >>= k) q Q := by
  rw [ofModel_split, LawfulMonad.bind_assoc]; exact Trk.call h u
theorem call_pure {k : γ → Host G α} {c} (u : Trk X log (k c) q Q) : Trk X log (ofModel (pure c) >>= k) q Q :=
  Trk.call (runs_pure c) u
theorem computes_each {n : ℕ} {f : Fin n → Prg γ} {a : Fin n → γ} (h : ∀ i, Computes X (f i) (a i)) : Computes X (each n f) a := by
  induction n with
  | zero => exact (Subsingleton.elim a Fin.elim0) ▸ computes_pure _
  | succ n ih => exact (h 0).bind ((ih fun i => h i.succ).bind (by
      rw [show (Fin.cons (a 0) fun i => a i.succ : Fin (n + 1) → γ) = a from Fin.cons_self_tail a]; exact computes_pure _))
theorem long_computes (X : Tables) (y : Bytes) : ∃ d, Computes X (longHash y) d :=
  ⟨_, (computes_each fun _ => by exact computes_ora _).bind (computes_hashAt _ _)⟩
theorem Hashed.mono {l y d} (h : Hashed X log y d) (u : log <:+ l) : Hashed X l y d := ⟨h.1, List.Subset.trans h.2 u.subset⟩
theorem feed_cons {S : Type} (call : S → ℕ → Bytes → Mo (γ × S)) (p d L s) (k : List γ × S → Host G α) :
    feed ofModel call ((p, d) :: L) s >>= k = ofModel (call s p d) >>= fun y => feed ofModel call L y.2 >>= fun r => k (y.1 :: r.1, r.2) := by
  simp only [feed, LawfulMonad.bind_assoc, pure_bind]
abbrev Apart (t : MoulinMajority.Task G) : Prop := Set.InjOn G.point t.parties
theorem party_point (ht : Apart t) {s : Session G} (e : s.t = t) (hj : j ∈ t.parties) : s.party (G.point j) = some j := by
  rw [Session.party, e]
  obtain ⟨i, u⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, mem_olds.2 hj, decide_eq_true rfl⟩ :
    (t.partyList.find? (G.point · = G.point j)).isSome)
  rw [u, ht (mem_olds.1 (List.mem_of_find?_eq_some u)) hj (by simpa using List.find?_some u)]

structure Mid (t U : MoulinMajority.Task G) (b : Board G) (s : Session G) (T : Party G → Prop) (N : List (Party G)) (y : Told) : Prop where
  (t' : s.t = t) (inquiry : s.inquiry = none) (opened : s.opened ≠ 0) (noted : s.noted = N) (found : s.found = y)
  (dead : N ≠ [] → s.live = false)
  round : match s.round with | some F => F.b = b ∧ ∀ j, F.taken j = true ↔ T j | none => ∀ j ∈ t.parties, T j
  whole : s.whole = U
variable {U : MoulinMajority.Task G} {s : Session G} {T : Party G → Prop} {N : List (Party G)} {y : Told}
theorem Mid.congr {T' : Party G → Prop} (h : Mid t U b s T N y) (e : ∀ j, T j ↔ T' j) : Mid t U b s T' N y := by
  rwa [← show T = T' from funext fun j => propext (e j)]
theorem owing_nil {F : Round G} (h : F.owing t = []) (hj : j ∈ t.parties) : F.taken j = true := by
  simpa using List.filter_eq_nil_iff.1 h j (mem_olds.2 hj)
theorem Mid.note (h : Mid t U b s T N y) (hj : j ∉ N) (d : Bytes) : ∃ r s', s.note j d = some (r, s') ∧ (r = .error ∨ r = .waits) ∧
    Mid t U b s' (fun i => T i ∨ i = j) (N ++ [j]) (blame U j d y) := by
  obtain ⟨rfl, h2, h3, rfl, rfl, h6, h7, h8⟩ := h
  rw [Session.note, if_neg hj, h8]
  rcases e : s.round with _ | F <;> rw [e] at h7 <;> dsimp only
  · exact ⟨_, _, rfl, .inl rfl, rfl, h2, h3, rfl, rfl, fun _ => rfl, fun i u => .inl (h7 i u), rfl⟩
  · have up (i) : Function.update F.taken j true i = true ↔ T i ∨ i = j := by
      by_cases c : i = j
      · simp [c]
      · simp [c, h7.2]
    split_ifs with c
    · exact ⟨_, _, rfl, .inl rfl, rfl, h2, h3, rfl, rfl, fun _ => rfl, fun i u => (up i).1 (owing_nil c u), rfl⟩
    · exact ⟨_, _, rfl, .inr rfl, rfl, h2, h3, rfl, rfl, fun _ => rfl, ⟨h7.1, up⟩, rfl⟩
theorem Mid.complains (h : Mid t U b s T N y) (o : s.round.isSome ∨ N ≠ []) (a : j ∈ t.signers ∨ ¬ T j ∨ j ∈ b.readers t) (d : Bytes) :
    s.takeComplaint j d = s.note j d := by
  have fl := h.round
  rw [Session.takeComplaint, if_neg h.opened, h.inquiry, if_neg (by simp),
    if_neg (fun z => o.elim (fun o => by simp [Option.isNone_iff_eq_none.1 z.1] at o) fun o => o (h.noted ▸ z.2)), if_neg]
  rintro ⟨c, F, e, c', c''⟩
  rw [Option.mem_def.1 e] at fl
  rw [h.t'] at c c''
  rcases a with a | a | a
  exacts [c a, a ((fl.2 j).1 c'), c'' (fl.1 ▸ a)]
variable {O : Type} (K : Kem) (out : Turn → Session G → Option O) (d : Party G → Bytes)
theorem feed_complaints (ht : Apart t) {k : List Took × Session G → Host G α} : ∀ (L : List (Party G)) {s T N y}, L.Nodup →
    (∀ j ∈ L, j ∈ t.parties ∧ j ∉ N) → (∀ j ∈ L, j ∈ t.signers ∨ ¬ T j ∨ j ∈ b.readers t) → Mid t U b s T N y →
    s.round.isSome ∨ N ≠ [] →
    (∀ ys s', Mid t U b s' (fun i => T i ∨ i ∈ L) (N ++ L) (L.foldl (fun y j => blame U j (d j) y) y) → Trk X log (k (ys, s')) q Q) →
    Trk X log (feed ofModel (Session.calls K out).complaint (L.map fun j => (G.point j, d j)) s >>= k) q Q
  | [], s, T, N, y, _, _, _, h, _, u => u [] s (by simpa using h)
  | j :: L, s, T, N, y, nd, hL, hR, h, o, u => by
    obtain ⟨r, s', e, -, h'⟩ := h.note (hL j List.mem_cons_self).2 (d j)
    rw [List.map_cons, feed_cons]
    have : (Session.calls K out).complaint s (G.point j) (d j) = pure (r, s') := by
      simp only [Session.calls, Session.onParty, party_point ht h.t' (hL j List.mem_cons_self).1, Option.bind_some,
        h.complains o (hR j List.mem_cons_self), e, Option.getD_some]
    rw [this]
    refine call_pure (feed_complaints ht L nd.of_cons (fun i m => ⟨(hL i (List.mem_cons_of_mem _ m)).1, ?_⟩) (fun i m => (hR i (List.mem_cons_of_mem _ m)).imp_right (.imp_left fun a c =>
      c.elim a fun c => (List.nodup_cons.1 nd).1 (c ▸ m))) h' (.inr (by simp)) fun ys s'' h'' => u _ _ ?_)
    · rw [List.mem_append, List.mem_singleton, not_or]
      exact ⟨(hL i (List.mem_cons_of_mem _ m)).2, fun c => (List.nodup_cons.1 nd).1 (c ▸ m)⟩
    · rw [List.append_assoc] at h''
      exact h''.congr fun i => by simp [or_assoc]
def Quiet (ys : List Took) : Prop := ∀ r ∈ ys, r = .error ∨ r = .waits
theorem Mid.take (h : Mid t U b s T N y) (hj : j ∈ t.parties) (hT : ¬ T j) (hN : j ∉ N) (d : Bytes)
    (open' : N ≠ [] ∨ b.parts t j d = none ∨ ∃ i ∈ t.parties, ¬ T i ∧ i ≠ j) : ∃ l r s', Runs X (s.take j d).run l (some (r, s')) ∧
    (r = .error ∨ r = .waits) ∧ Mid t U b s' (fun i => T i ∨ i = j) (if b.parts t j d = none then N ++ [j] else N)
      (if b.parts t j d = none then blame U j d y else y) := by
  have fl := h.round
  rcases e : s.round with _ | F <;> rw [e] at fl
  · exact (hT (fl j hj)).elim
  have tk : F.taken j = false := by simpa using fun c => hT ((fl.2 j).1 c)
  rw [Session.take, e]
  dsimp only
  rw [Round.take, tk, if_neg Bool.false_ne_true, h.t', fl.1]
  rcases pe : b.parts t j d with _ | p
  · obtain ⟨r, s', e', hr, h'⟩ := h.note hN d
    exact ⟨[], r, s', by simp only [Option.map_none, e']; exact runs_pure _, hr, by simpa using h'⟩
  · obtain ⟨z, hz⟩ := long_computes X (untagged p)
    have up (i) : Function.update F.taken j true i = true ↔ T i ∨ i = j := by
      by_cases c : i = j
      · simp [c]
      · simp [c, fl.2]
    obtain ⟨l, lg, run⟩ : ∃ l lg, Runs X (if b.Awaits t j then s.log.mapM fun L => L.note j <$> compute (longHash (untagged p)) else pure s.log : Mo _).run l
        (some lg) := by
      split_ifs
      · cases s.log with
        | none => exact ⟨_, _, runs_pure _⟩
        | some L => exact ⟨_, _, runs_bind (runs_map (runs_compute hz)) (runs_pure _)⟩
      · exact ⟨_, _, runs_pure _⟩
    simp only [Option.map_some, reduceCtorEq, if_false]
    by_cases c : Round.owing t { F with got := Function.update F.got j (some p), taken := Function.update F.taken j true } = []
    · have dead : s.live = false := h.dead fun n => by
        rcases open' with a | a | ⟨i, a, a', a''⟩
        · exact a n
        · rw [pe] at a; cases a
        · exact ((up i).1 (owing_nil c a)).elim a' a''
      refine ⟨[] ++ l, .error, { s with log := lg, round := none }, runs_bind run ?_, .inl rfl, h.t', h.inquiry, h.opened, h.noted, h.found,
        h.dead, fun i u => (up i).1 (owing_nil c u), h.whole⟩
      rw [if_pos (by rw [← fl.1]; exact c), Session.land, if_pos (by simp [dead]), ← h.t']
      exact runs_pure _
    · refine ⟨[] ++ l, .waits, { s with log := lg, round := some ⟨b, Function.update F.got j (some p), Function.update F.taken j true⟩ },
        runs_bind run ?_, .inr rfl, h.t', h.inquiry, h.opened, h.noted, h.found, h.dead, ⟨rfl, up⟩, h.whole⟩
      rw [if_neg (by rw [← fl.1]; exact c), ← h.t']
      exact runs_pure _
theorem feed_failing (ht : Apart t) {k : List Took × Session G → Host G α} : ∀ (L : List (Party G)) {s T N y log}, L.Nodup →
    (∀ j ∈ L, j ∈ t.parties ∧ ¬ T j ∧ j ∉ N) → Mid t U b s T N y → (N ≠ [] ∨ ∃ i ∈ t.parties, ¬ T i ∧ (i ∈ L → b.parts t i (d i) = none)) →
    (∀ log' ys s' N', log <:+ log' → Quiet ys → Mid t U b s' (fun i => T i ∨ i ∈ L) N'
      ((L.filter fun j => b.parts t j (d j) = none).foldl (fun y j => blame U j (d j) y) y) → Trk X log' (k (ys, s')) q Q) →
    Trk X log (feed ofModel (Session.calls K out).take (L.map fun j => (G.point j, d j)) s >>= k) q Q
  | [], s, T, N, y, log, _, _, h, _, u => u log [] s N List.suffix_rfl (by simp [Quiet]) (by simpa using h)
  | j :: L, s, T, N, y, log, nd, hL, h, o, u => by
    obtain ⟨hj, hT, hN⟩ := hL j List.mem_cons_self
    have nj := (List.nodup_cons.1 nd).1
    obtain ⟨l, r, s', run, hr, h'⟩ := h.take (X := X) hj hT hN (d j) (o.imp_right fun ⟨i, a, a', a''⟩ => by
      by_cases c : i = j
      · exact .inl (c ▸ a'' (c ▸ List.mem_cons_self))
      · exact .inr ⟨i, a, a', c⟩)
    rw [List.map_cons, feed_cons]
    have : (Session.calls K out).take s (G.point j) (d j) = s.take j (d j) := by
      simp only [Session.calls, party_point ht h.t' hj, Option.elim_some]
    rw [this]
    refine Trk.call run (feed_failing ht L nd.of_cons (fun i m => ?_) h' ?_ fun log' ys s'' N' hl qu h'' => u _ _ _ N' ?_ ?_ ?_)
    · obtain ⟨a, a', a''⟩ := hL i (List.mem_cons_of_mem _ m)
      have ne : i ≠ j := fun c => nj (c ▸ m)
      exact ⟨a, by simp [a', ne], by split_ifs <;> simp [a'', ne]⟩
    · by_cases c : b.parts t j (d j) = none
      · exact .inl (by simp [c])
      · rw [if_neg c]
        exact o.imp_right fun ⟨i, a, a', a''⟩ => ⟨i, a, fun e => e.elim a' fun e => c (e ▸ a'' (e ▸ List.mem_cons_self)),
          fun m => a'' (List.mem_cons_of_mem _ m)⟩
    · exact (List.suffix_append _ _).trans hl
    · exact List.forall_mem_cons.2 ⟨hr, qu⟩
    · rw [List.filter_cons]
      by_cases c : b.parts t j (d j) = none <;> simp only [c, if_true, if_false, decide_true, decide_false, List.foldl_cons,
        Bool.false_eq_true] at h'' ⊢ <;> exact h''.congr fun i => by simp [or_assoc]
end Refine.MoulinMajorityFull.Coordinator.Lifted
