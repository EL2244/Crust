import ExactSeeds.Robust.Proof.SpeaksDefs
/-! The laws of the parts of the act of sending in the two games. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}
open SlotRuns.Proof (beside)
variable {m : X.Mem} {T : X.Tb} {root : X.G.Dg}

section Closing
variable {Q σ : Type} {A : Q → Type} (side : X.G.Side X.ρ Q A σ)
/-- The act after the message `b`. -/
def closing (m : X.Mem) (i : X.G.H) (n : ℕ) (u : X.G.Sight) (root : X.G.Dg) (b : X.G.Packet) (x : σ) : Prog Q A (X.G.Answer X.ρ × X.Mem × σ) :=
  let note (keep : Prop) (l : List X.G.Said) : X.Mem :=
    { m.put u.au i n (if u.Goes X.t ∧ keep then some u else none) with trail := update m.trail i (l ++ [⟨n, u, b, none⟩]) }
  if u.Reveals X.t then do
    match ← side.reveals i u.prev root x with
    | (some z, x) => pure (.revealed z, note True ((m.trail i).map fun w =>
        if w.n = n ∧ w.u.au = u.au ∧ w.u.round + 1 = u.round then { w with entry := some z.1 } else w), x)
    | (none, x) => closes side m i u.au n x
  else do
    let (h, x) ← (u.check X.t).elim (pure (none, x)) (side.commits m i u · x)
    pure (.sent b h, note (u.check X.t ≠ none → h ≠ none) (m.trail i), x)
theorem speaks_eq (last : Robust.Answer X.ρ) (x : σ) :
    speaks X.pk side m i n v last root x = side.sends m i v last x >>= fun r => closing side m i n v root r.1 r.2 := by
  unfold speaks closing
  refine congrArg _ (funext fun ⟨b, x⟩ => ?_)
  dsimp only
  by_cases h : v.Reveals X.t
  · rw [if_pos h, if_pos h]
    refine congrArg _ (funext fun ⟨z, x⟩ => ?_)
    cases z
    · rfl
    · congr!
  · rw [if_neg h, if_neg h]
/-- The rounds that parties have sent, after a message, and after a reveal of the entry `e`. -/
def trailed (m : X.Mem) (i : X.G.H) (n : ℕ) (v : X.G.Sight) (b : X.G.Packet) : X.G.H → List X.G.Said :=
  update m.trail i (m.trail i ++ [⟨n, v, b, none⟩])
def trailedWith (m : X.Mem) (i : X.G.H) (n : ℕ) (v : X.G.Sight) (b : X.G.Packet) (e : X.G.tallies.Entry) : X.G.H → List X.G.Said :=
  update m.trail i (((m.trail i).map fun w => if w.n = n ∧ w.u.au = v.au ∧ w.u.round + 1 = v.round then { w with entry := some e } else w) ++
    [⟨n, v, b, none⟩])
variable {side} {b : X.G.Packet}
theorem closing_reveal {x x' : σ} {z : X.G.Shown} (h : v.Reveals X.t) (e : side.reveals i v.prev root x = pure (some z, x')) :
    closing side m i n v root b x = pure (.revealed z, spoke m i n v (trailedWith m i n v b z.1), x') := by
  simp only [closing, if_pos h, e, pure_bind, and_true, spoke, trailedWith]
theorem closing_plain {x : σ} (h : ¬ v.Reveals X.t) (k : v.check X.t = none) :
    closing side m i n v root b x = pure (.sent b none, spoke m i n v (trailed m i n v b), x) := by
  simp only [closing, if_neg h, k, Option.elim_none, pure_bind, ne_eq, not_true, false_imp_iff, and_true, spoke, trailed]
theorem closing_commit {x : σ} {ω : Type} {host : (z : Q) → ω → PMF (A z × ω)} {t : ω} {law : PMF (X.G.Dg × σ × ω)} (h : ¬ v.Reveals X.t)
    (k : v.check X.t = some q) (e : lawWith host (side.commits m i v q x) t = law.map fun r => ((some r.1, r.2.1), r.2.2)) :
    lawWith host (closing side m i n v root b x) t =
      law.map fun r => ((.sent b (some r.1), spoke m i n v (trailed m i n v b), r.2.1), r.2.2) := by
  simp only [closing, if_neg h, k, Option.elim_some, lawWith_seq, e, PMF.bind_map, comp_def, lawWith_pure, ne_eq, reduceCtorEq,
    not_false_eq_true, imp_self, and_true, spoke, trailed]
  rfl
end Closing

theorem act_bind {α β : Type} {i j : Fintype α} {k l : Nonempty α} {f g : α → PMF β} (h : ∀ a, f a = g a) :
    (@unif α i k).bind f = (@unif α j l).bind g := by
  cases Subsingleton.elim i j
  exact congrArg _ (funext h)
theorem unif_flat : (unif X.G.Packet).map flat = unif X.words.Msg :=
  unif_map_equiv (α := X.G.Packet) (β := X.words.Msg) ⟨flat, fun d c e => d ⟨c, e⟩, fun _ => rfl, fun _ => rfl⟩
theorem left_sends (last : Robust.Answer X.ρ) : lawWith X.leftHost ((X.boxed μ).sends m i v last y) (L, T) =
    (unif X.G.Packet).map fun d =>
      ((boxPacket μ m y.1.1 L.1 i v (flat d), y), (wordsAfter L.1 (sendCall μ m y.1.1 i v) (flat d), L.2), T) := by
  have e : (unif X.words.Msg).map (fun d => ((boxPacket μ m y.1.1 L.1 i v d, y), (wordsAfter L.1 (sendCall μ m y.1.1 i v) d, L.2), T)) = _ :=
    (congrArg (PMF.map _) unif_flat.symm).trans (PMF.map_comp ..)
  refine Eq.trans ?_ e
  dsimp only [boxed, withAccounts]
  rw [lawWith_map, lawWith_call_seq]
  simp only [beside, RobustTools.Wording.ideal, PMF.map_comp, PMF.bind_map, comp_def, lawWith_pure, PMF.map_bind, PMF.pure_map]
  refine act_bind fun _ => congrArg PMF.pure ?_
  unfold wordsAfter
  congr!
theorem right_sends (last : Robust.Answer X.ρ) {shown st'} (h : lawWith (X.rightHost μ)
      (each X.G.most fun a => x.shows X.t v i X.asks last a) ((st, W), T) = .pure (shown, (st', W), T)) :
    lawWith (X.rightHost μ) (X.revealer.sends m i v last x) ((st, W), T) = (unif X.G.Msg).bind fun e => (unif X.G.Packet).map fun d =>
      (x.forms X.A X.t m v i (truth shown fun a z => if opens x v i a z then
          (if opens x v i a z then (X.showing ⟨m, v, opens x v i⟩ st').f a (μ.mask · X.G.plus) z else 0) else e a z) d,
        (st', W.note (X.showing ⟨m, v, opens x v i⟩ st')), T) := by
  dsimp only [revealer]
  rw [lawWith_seq, h, PMF.pure_bind, lawWith_call_seq]
  simp only [beside, Setup.inner, vaultReal, PMF.pure_map, PMF.pure_bind, lawWith_sample_seq, lawWith_pure]
  refine act_bind fun _ => act_bind fun _ => congrArg PMF.pure (Prod.ext (congrArg (x.forms X.A X.t m v i · _) ?_) rfl)
  congr!
/-- The salt and the digest of a commitment, with the table after the call. -/
def sealing (T : X.Tb) (g : X.G.Dg) (i : X.G.H) (e : X.G.tallies.Entry) : PMF (X.G.Salt × X.G.Dg × X.Tb) :=
  (unif X.G.Salt).bind fun salt => (ro X.G.uniform (.tally (.commit g i e salt)) T).map (salt, ·)
theorem left_commits (h : y.1.2.Open v.g i (v.frame q)) : lawWith X.leftHost ((X.boxed μ).commits m i v q y) (L, T) =
    ((X.entries ⟨v.g, i, v.frame q, X.ownEntry μ m y.1.1 v q i⟩ L.2).bind fun r => (sealing T v.g i r.1.1).map fun w =>
      (w.2.1, (((y.1.1, commitAt y.1.2 v i q r.1.1 w.1 r.1.2), y.2) : X.Party), ((L.1, r.2), w.2.2))).map
        fun r => ((some r.1, r.2.1), r.2.2) := by
  simp only [boxed, withAccounts, if_pos h, RobustTools.Committing.State.commitTo, via_bind, via_sample, via_call, via_pure, leftCall,
    lawWith_map, lawWith_seq, lawWith_call, lawWith_sample, beside, PMF.map_comp, PMF.bind_map, comp_def, lawWith_pure, PMF.map_bind,
    PMF.pure_map, sealing]
  rfl
theorem right_commits {w : X.St × VaultLog X.G} (h : x.tally.Open v.g i (v.frame q)) :
    lawWith (X.rightHost μ) (X.revealer.commits m i v q x) (w, T) =
    ((unif X.G.tallies.Entry).bind fun e => (sealing T v.g i (entryOf m x v i q e)).map fun r =>
      (r.2.1, ({ x with tally := commitAt x.tally v i q (entryOf m x v i q e) r.1 (Fixes m x v i q) } : X.G.Log), (w, r.2.2))).map
        fun r => ((some r.1, r.2.1), r.2.2) := by
  simp only [revealer, simulator, if_pos h, RobustTools.Committing.State.draw, RobustTools.Committing.State.commitTo, via_bind, via_sample,
    via_call, via_pure, rightCall, lawWith_map, lawWith_seq, lawWith_call, lawWith_sample, beside, PMF.map_comp, PMF.bind_map, comp_def,
    lawWith_pure, PMF.map_bind, PMF.pure_map, sealing]
  congr! 3
/-- The call of a commitment changes the table at a tally only. -/
theorem sealing_table {g e w} (h : w ∈ (sealing T g i e).support) : ∀ z, (∀ b, z ≠ .tally b) → w.2.2 z = T z := by
  simp only [sealing, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨salt, -, r, hr, rfl⟩ := h
  intro z k
  rw [(mem_ro _ hr).1, update_of_ne (k _)]
theorem truth_masked (shown : Fin X.G.most → Robust.Answer X.ρ) (e : X.G.Msg) (a : Fin X.G.most) (h : X.Masked z) :
    truth shown e a z = e a z := by
  rcases z with ⟨_ | _ | _, w⟩ | _ | _
  · exact h.elim
  · cases w
    · rfl
    · exact h.elim
  · exact h.elim
  · rfl
  · rfl
end ExactSeeds.Robust.Proof.Setup
