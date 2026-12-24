import MoulinMajority.Sealed.Identify.Proof.ValuesCause
import MoulinMajority.Sealed.Identify.Proof.Clash
import MoulinMajority.Sealed.Identify.Proof.Top
/-! # A party that the cheaters never name is late only with cause -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
open MoulinMajority.Packed
theorem phases_fair (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (kept : key ∈ w.pub.1) {i} (hi : i ∈ t.signers) (hj : j ∉ G.corrupt) {o rid} (n : ℕ) :
    ∀ {p signed m} {z : St D}, Fair w j m z → Unused t c j n m z → Rests t o rid c h.th p m z → (p.key = key ∧ ∀ τ, p.image τ ≠ none → τ < 32) →
      Gn w.o j (phases (D := D) dec t w.pub.1 i c h n p signed) m z fun _ m' z' => Clashed w m' ∨ Fair w j m' z' := by
  induction n with
  | zero => exact fun f _ _ _ => .inr f
  | succ n ih =>
    intro p signed m z f un rests pk
    rw [phases]
    refine Gn.bind (Gn.hear fun a z₁ _ fr cm => ?_)
    obtain ⟨f₁, un₁⟩ := (frame_unused hj (n + 1)).ask m z z₁ {} ⟨f, un⟩ fr cm
    have rests₁ := rests.free f.1 fr (m, {})
    split
    swap
    · exact .inr f₁
    rename_i ts msg e
    have test : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, p.image τ ≠ none := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
    obtain ⟨v', door⟩ := door_sign (w := w) ⟨ok, S, key, K, ht⟩ rests₁ n ts msg (holding G V D.level w.pub.1 p.key)
    have first : Gn w.o j (give (D := D) t.signers true c fun _ => .sign n ⟨holding G V D.level w.pub.1 p.key, t.signers, msg, .attempts ts⟩) m (noted (m, {}) z₁)
        fun _ m' z' => Fair w j m' z' ∧ Unused t c j n m' z' :=
      (gather_fair hj f₁ (fun _ _ => rfl) fun _ js old z₂ b₂ l₂ keep => by
        obtain ⟨held, a, ha, -, idle⟩ := rests₁ j (mem_sdiff.2 ⟨js, hj⟩)
        obtain ⟨-, a', ha', free⟩ := un₁ js
        cases ha.symm.trans ha'
        exact sign_cause b₂ l₂ ht (idle.resolve_left old) pk.1 (free _ n.succ_pos le_rfl) (keep _ _ held ha) test pk.2).mix
        (give_unused (T := t.signers) (opens := true) (x := fun _ => .sign n ⟨holding G V D.level w.pub.1 p.key, t.signers, msg, .attempts ts⟩) hj f₁.1 un₁.down
          fun _ => Nat.le_refl n) fun _ _ _ a b => ⟨a, b⟩
    refine Gn.bind (((frame_unused hj n).late (fun k e _ _ => by cases e; exact ⟨trivial, Nat.le_refl n⟩) _ _ _ _ _ _ _ (.inr ⟨_, _, rfl⟩) first).mix
      (late_rule hG ht ok kept hi _ _ f₁.1 door nofun (akin_sign hG (ok.after hG) (by rwa [Task.after_old]) p ts msg) (.inr ⟨_, _, rfl⟩))
      fun y m₂ z₂ ⟨f₂, un₂⟩ out => ?_)
    rcases y with y | y
    · exact .inr f₂
    refine Gn.bind (Gn.hear fun a z₃ _ f' cm' => ?_)
    obtain ⟨f₃, un₃⟩ := (frame_unused hj n).ask m₂ z₂ z₃ {} ⟨f₂, un₂⟩ f' cm'
    rcases out with cl | out
    · exact (clashed_on spares_phases f₃.1 cl).toN
    · exact ih f₃ un₃ (out.2.free f₂.1 f' _) ⟨pk.1, fun τ e => pk.2 τ fun c => e (by dsimp only; rw [c, ite_self])⟩
theorem rest_fair (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (kept : key ∈ w.pub.1) (reads : Reads D dec) {i} (hi : i ∈ t.signers) (hj : j ∉ G.corrupt)
    {n κ x e} (f : Fair w j m z) (tied : Tied w t h e c m z) (valid : ∀ j ∈ t.signers \ G.corrupt, Valid w t h e j (x j))
    (done : (t.plan.party t i).after h.log.gots = .done κ) (len : h.log.rounds.length = lock t + 1) :
    Gn w.o j (rest (D := D) t h dec w.pub.1 i key c n κ x) m z fun _ m' z' => Clashed w m' ∨ Fair w j m' z' := by
  obtain ⟨o, door⟩ := door_commit (w := w) hG ht ok hi ⟨key, 0, 0, fun _ => none⟩ tied valid done len
  have un : Unused t c j n m z := fun js =>
    let ⟨held, a, ha, wa⟩ := tied.procs j (by rw [len, taggers_late le_rfl]; exact mem_sdiff.2 ⟨js, hj⟩); ⟨held, a, ha, fun k _ _ => wa.phases k⟩
  have first : Gn w.o j (give (D := D) t.signers false c x) m z fun _ m' z' => Fair w j m' z' ∧ Unused t c j n m' z' :=
    (show Gn w.o j (give (D := D) t.signers false c x) m z fun _ => Fair w j from gather_fair hj f (fun js o => by
      obtain ⟨_, -, _, _, _, e, -⟩ := valid j (mem_sdiff.2 ⟨js, hj⟩); rw [e] at o; exact o.elim) nofun).mix (give_unused hj f.1 un fun js => by
      obtain ⟨_, -, _, _, _, e, -⟩ := valid j (mem_sdiff.2 ⟨js, hj⟩); rw [e]; trivial) fun _ _ _ a b => ⟨a, b⟩
  refine Gn.bind (((frame_unused hj n).late (phase := none) (fun _ e => nomatch e) _ _ _ _ _ _ _ (.inl rfl) first).mix
    ((late_rule hG ht ok kept hi some _ f.1 door (fun _ => ⟨rfl, fun e => by simp [e] at len, fun j hj =>
      legible_load hG ht ok reads hi tied done len _ j (mem_sdiff.1 hj).1⟩) (akin_load hG (ok.after hG) (by rwa [Task.after_old]) key _ _) (.inl rfl)).and
      (late_lands _ _ _ _ _ _ _ (lands_load (told_few hG ⟨ok, S, key, K, ht⟩ hi done len)))) fun y m₁ z₁ ⟨f₁, un₁⟩ ⟨out, lands⟩ => ?_)
  rcases y with y | ⟨_ | p, h'⟩
  · exact .inr f₁
  · exact .inr f₁
  rcases out with cl | out
  · exact (clashed_on spares_phases f₁.1 cl).toN
  · exact phases_fair hG ht ok kept hi hj n f₁ un₁ (out p rfl p rfl) (lands p h' rfl)
theorem batch_fair (hG : G.Ok) (reads : Reads D dec) {S : List (Party G)} {key K i n} (ok : (Task.batch S.toFinset key K).Ok)
    (hi : i ∈ (Task.batch S.toFinset key K).signers) (hj : j ∉ G.corrupt) (f : Fair w j m z) :
    Gn w.o j (batch (D := D) dec w.pub.1 S i key K n) m z fun _ m' z' => Clashed w m' ∨ Fair w j m' z' := by
  rw [batch]
  refine Gn.bind (Gn.hear fun a z₁ _ fr cm => Gn.bind (Gives.toN (Gives.modify ?_)))
  have f₁ : Fair w j { m with procs := m.procs ++ S.map fun j => (j, a.proc j) } z₁ := f.free fr cm
  refine Gn.bind ((gather_fair (z := z₁) hj f₁ (fun _ _ => rfl) fun _ js _ z₂ b₂ l₂ _ => start_cause b₂ l₂ ⟨ok, _, _, _, rfl⟩ js).mix
    (start_rule (t := .batch S.toFinset key K) (c := a.proc) (z := z₁) rfl f₁.1 fun j hj =>
      List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 hj, rfl⟩)) fun x m₂ z₂ f₂ ⟨b₂, le, eqm, tr, _, said⟩ => ?_)
  dsimp only
  split
  · exact .inr f₂
  rename_i none
  have kept : key ∈ w.pub.1 := by
    obtain ⟨j, hj, hc⟩ := some_honest hG ok
    rcases said j (mem_sdiff.2 ⟨hj, hc⟩) with ⟨e, -⟩ | ⟨u, -, -, adm, -⟩
    exacts [absurd e (sorted_none none hj).1, kept_of_admits f.1 adm]
  refine Gn.bind (Gives.toN (Gives.point (Gn.bind (Gives.toN (Gives.point (Gn.bind (Gives.toN (Gives.point (Gn.bind ?_)))))))))
  refine ((frame_fair hj).early _ _ _ (fun _ => by exact trivial) m₂ z₂ f₂).mix
    (early_rule hG ⟨ok, _, _, _, rfl⟩ reads key hi _ _ ⟨a.source, _, 0⟩ _ m₂ z₂ b₂ (by generalize Plan.party _ _ _ = p; cases p <;> first | rfl | exact (PartySteps.after_nil _).symm)
      (.inl ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩)) fun y m₃ z₃ f₃ u => ?_
  · exact funext fun j => by simp only [only]; split_ifs <;> rfl
  · rcases said j hj with ⟨e, -⟩ | ⟨u, e, -, adm, p⟩
    · exact absurd e (sorted_none none (mem_sdiff.1 hj).1).1
    · refine ⟨by rw [eqm]; exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 (mem_sdiff.1 hj).1, rfl⟩), adm, p.trans ?_⟩
      simp only [only, if_pos (mem_sdiff.1 hj).1, e]
  rcases y with y | ⟨κ, h', x'⟩
  · exact .inr f₃
  rcases u with u | ⟨-, e', tied, valid, done, len⟩
  · exact (clashed_on (spares_rest (t := .batch S.toFinset key K) (h := h') (dec := dec) (c := a.proc) (pub := w.pub.1) (i := i) (key := key) (n := n) (κ := κ) (x := x'))
      f₃.1 u).toN
  · exact rest_fair hG rfl ok kept reads hi hj f₃ tied valid done len
theorem life_fair (hG : G.Ok) (reads : Reads D dec) (hj : j ∉ G.corrupt) {key : KeyInfo} {k : ℕ} (hk : 4 ≤ k ∧ k ≤ 32 ∧ 4 ∣ k) (n : ℕ) {p : Selector G}
    (f : Fair w j m z) (hp : Two p) : Gn w.o j (lifetime (D := D) dec w.pub.1 key k n p) m z fun _ m' z' => Clashed w m' ∨ Fair w j m' z' := by
  induction n generalizing p z m with
  | zero => exact .inr f
  | succ n ih =>
    rw [lifetime]
    refine Gn.bind (Gn.hear fun a z₁ _ hf cm => ?_)
    have f₁ : Fair w j m z₁ := f.free hf cm
    change Gn w.o j _ m z₁ _
    split
    swap
    · exact .inr f₁
    rename_i p₁ i W e
    have e1 : (p.pick key.committee a.search).1 = p₁ := congrArg Prod.fst e
    have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨hA, -, -, hon⟩ := Bound.pick_prefix e2
    have ok : (Task.batch (i :: W).toFinset key ((if p₁.failed then 4 else k : ℕ) : Size)).Ok :=
      ⟨fun j hj => hon j (hA.subset (List.mem_toFinset.1 hj)), ⟨i, by simp [Task.parties]⟩, pick_size' hp e2, by
        dsimp only; split_ifs
        exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    subst e1
    obtain ⟨okw, keep, -⟩ := Bound.widen_task e2 ok
    generalize hw : (p.pick key.committee a.search).1.widen key.committee (i :: W) = sw at okw keep ⊢
    rcases sw with ⟨S, k', w'⟩
    dsimp only at okw keep ⊢
    have hi : i ∈ (Task.batch S.toFinset key ⟨if (p.pick key.committee a.search).1.failed then 4 else k, k', w'⟩).signers := by
      rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self
    refine Gn.bind ((batch_fair hG reads okw hi hj f₁).mix ((batch_rule hG reads okw hi f₁.1).and (spares_batch m z₁ f₁.1)) fun ⟨y, b⟩ m₂ z₂ u ⟨h, h₂, _⟩ => ?_)
    have clash (cl : Clashed w m₂) {q} {g : _ → _} : Gn w.o j (lifetime (D := D) dec w.pub.1 key k n q >>= fun r => pure (g r)) m₂ z₂
        fun (_ : Selector G × List (List (Party G) × Finding G)) m' z' => Clashed w m' ∨ Fair w j m' z' :=
      Gives.toN (Gives.bind ((spares_lifetime m₂ z₂ h₂).mono fun _ _ _ v => Gives.pure (.inl (cl.mono v.2.1))))
    rcases u with cl | f₂
    · exact clash cl
    rcases h with cl | ⟨-, h⟩
    · exact clash cl
    have two : Two (p.after key.committee a.search b) := by cases b <;> exact fun e he => hp e (pick_disputes _ p a.search ▸ he)
    rcases y with _ | y
    · exact Gn.bind ((ih (p := p.after key.committee a.search b) f₂ two).mono fun _ _ _ u => u)
    have two' : Two ((p.after key.committee a.search b).note key.committee (i :: W) y) := fun e he => by
      rw [(note_fields _ _ _ _).2.1] at he
      refine (((foldl_addNew _ _).2 e).1 he).elim (two e) fun u => ?_
      rcases h y rfl with h' | ⟨-, h'⟩
      · exact (h'.2.1 e u).1
      · rw [h'] at u; cases u
    exact Gn.bind ((ih (p := (p.after key.committee a.search b).note key.committee (i :: W) y) f₂ two').mono fun _ _ _ u => u)
/-- At each table. -/
theorem ends_fair (hG : G.Ok) (reads : Reads D dec) (hj : j ∉ G.corrupt) (B : Cheaters D) (spare : B.Spare j) (n) (o : Table G) :
    ∀ y ∈ (fixed o ((model D).play G.corrupt (B.joined dec n))).support, (∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨
      (j ∈ y.1.1.2.2.2 → Excused j (y.2.state j).1.1 y.2.log) := fun y hy => by
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := mem_bind hy
  obtain ⟨w, r, rfl, e₁, e₂, kept, -, -⟩ := setup_ends hs
  dsimp only at e₁ e₂ hy
  subst e₁ e₂
  have f₀ : Fair w j {} ((⟨⟨w.pub, G.corrupt.toList.map .corrupt⟩, fun i => (w.st i, {}), sh⟩, []) : St D) :=
    ⟨⟨rfl, fun i => by simp [Log.Corrupt], fun _ => rfl, kept⟩, ⟨nofun, fun _ _ _ _ u => by simp at u⟩, nofun, fun _ _ _ u => by simp at u⟩
  rw [joined_eq, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hy
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  have g : Gn w.o j (do let a ← askCorrupt {}; pure (a.key, ← lifetime dec w.pub.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) :
      Coordinator D _) {} ((⟨⟨w.pub, G.corrupt.toList.map .corrupt⟩, fun i => (w.st i, {}), sh⟩, []) : St D) fun _ m z => Base w z ∧ (Clashed w m ∨ Fair w j m z) :=
    Gn.bind (Gn.hear fun a z' _ fr cm => by
      have f := f₀.free fr cm
      refine Gn.bind ((life_fair (p := {}) hG reads hj ?_ n f nofun).both base_steady f.1 fun _ _ _ b u => ⟨b, u⟩)
      split_ifs with e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at e; omega
      · omega)
  obtain ⟨tr, b, q⟩ := Wn.sound B spare g _ u hu
  exact q.imp (Clashed.out (y := (_, u.2)) b rfl) fun f late => by rw [b.st j]; exact f.2.2.1 late
theorem lateWithCause : LateWithCause := fun G V D dec B n _ _ hG reads gr hv hM =>
  (split_le hG gr hv hM le_rfl (tally_joined dec B n) _ (fun _ _ => False) fun o y m ⟨j, hj, spare, late, no⟩ => .inl (by
    rcases ends_fair hG reads hj B spare n o y m with c | f
    · exact c
    refine (sureApart G V D dec B n o hG reads y m).resolve_right fun s => no (f (late.elim id fun ⟨x, mx, sx⟩ => ?_))
    exact (mem_union.1 ((s x mx).2.2.1.2 j sx).2).resolve_left hj)).trans ((add_le_add (never _) le_rfl).trans_eq (zero_add _))
theorem timelySets (lined : LinedBelow) (carry : Carries) : TimelySetsBounded := fun G V D dec B N n n₀ M₀ S₀ M v hG room reads told spare gr hv hM => by
  intro c
  have u := split_le (c := c) hG gr hv hM (Nat.le_add_left ..) (tally_joined dec B n) (fun y g => Overrun N y.1 g)
    (fun _ g => Unlined g.log.pub.1 (fun i => (g.state i).2) ∧ Budget g.log) fun o y m ⟨calm, few, bad, kept, bud⟩ => by
      by_contra no
      obtain ⟨ne, lived, h⟩ := ((sure G V D dec B n o hG reads told y m kept).resolve_right fun a => no (a.imp_right fun a => ⟨a, bud⟩) : Fine y.1.1)
      have sub : G.corrupt ∪ y.1.1.2.2.2 ⊆ G.corrupt ∪ N := fun j hj => by_contra fun out => by
        have hc : j ∉ G.corrupt := fun a => out (mem_union_left _ a)
        obtain ⟨x, l, a, b, -⟩ := ((ends_fair hG reads hc B (spare j out) n o y m).resolve_left fun a => no (.inl a)) ((mem_union.1 hj).resolve_left hc)
        exact calm j out x _ _ l a b
      have big := ((hG.2 y.1.1.1.committee).2.2.resolve_left ne.ne_empty).2.1
      obtain ⟨-, h1, h2⟩ := bounded G y.1.1.1.committee (G.corrupt ∩ G.members y.1.1.1.committee) ((G.corrupt ∪ N) ∩ G.members y.1.1.1.committee) _ _ hG ne
        (inter_subset_inter subset_union_left (Subset.refl _)) inter_subset_right (by rw [inter_comm]; exact (hG.2 _).2.1)
        (by omega) (lived.life .start fun x hx => ((h x hx).2.grow sub).on (h x hx).1)
      rcases bad with e | ⟨z, e⟩
      · rw [zero_add] at h2; exact absurd h2 (not_le.2 e)
      · have := h1 z; rw [e] at this; cases this
  have w := carry lined G V _ D (B.joined dec n) n₀ M₀ S₀ M v hG room told gr hv hM
  have p (μ : ℝ) (m : 0 ≤ μ) : 0 ≤ v.collide 1 c μ := (gr.2.2 c c μ le_rfl m).2
  have e₁ (μ : ℝ) (m : 0 ≤ μ) := gr.1 c c μ μ le_rfl m le_rfl; have e₂ (μ : ℝ) (m : 0 ≤ μ) := gr.2.1 c c M μ le_rfl m
  have p₁ := p (1 / 2 ^ 384) (by positivity); have p₂ := p (1 / 2 ^ 512) (by positivity)
  have m₀ : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have m₁ : (0 : ℝ) ≤ 1 / 2 ^ 384 := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  have six : (0 : ℝ) ≤ 6 := by norm_num
  have x₀ : 0 ≤ rootTerm v G c M := add_nonneg (add_nonneg (mul_nonneg six (e₁ _ m₀).2.2.1) (e₂ _ m₁).2.2.1) (e₁ _ m₁).2.2.1
  have q (a : ℝ) (k : ℕ) (h : 0 ≤ a) : 0 ≤ a / 2 ^ k := div_nonneg h (pow_nonneg zero_le_two _)
  have a₀ : 0 ≤ blameError G + addedTerm v G c M :=
    add_nonneg (add_nonneg (mul_nonneg zero_le_two (q _ _ (Nat.cast_nonneg _))) (q _ _ (Nat.cast_nonneg _)))
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg six (e₁ _ m₀).2.2.2) (e₂ _ m₁).2.2.2) (e₁ _ m₁).2.2.2)
        (q _ _ (mul_nonneg six (sq_nonneg _)))) p₂) (q _ _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
  exact near_up (near_next (near_le u) w (add_nonneg p₁ p₂) x₀ a₀) (by rw [zero_add]) (le_of_eq (by ring))
set_option exponentiation.threshold 600 in
theorem lateFigures : LateFigures := fun G h => by
  simp only [Gains.counted, Sealed.own, h]
  norm_num
end MoulinMajority.Sealed.Identify.Sure
