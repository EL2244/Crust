import MoulinUnaided.Witness.Strong
/-! # One release excuses one signature

The relay goes on to round 4 and names two signatures under the released commitment hash, or one. -/
noncomputable section
namespace MoulinUnaided.Witness.Late
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Released
open IdealSigner (Oracle)
/-- The relay goes on to round 4. Only if party 0 notes the release of the signature's own mark does it hand in a holding that was born. -/
def twin (msg : Bytes) : Adversary (Released.scheme caps) (Forgery τ × Sig) := fun _ => do
  let f ← (relay msg).via toLate
  let r ← call (Move.step (S := Released.scheme caps) 0 2 (.inr (In.sum 0)))
  pure (if ∃ o ∈ r, Note.release (τ := τ) f.sig.ct ∈ o.2 then f else { f with origin := ⟨f.origin.key, { com with parties := ∅ }⟩ },
    { f.sig with z := offsetVec 1 })
theorem differ : offsetVec 0 ≠ offsetVec 1 := fun e => by
  have ev (g : ZMod 512) (j : Fin 5) : rot g (unitAt j) (finProdFinEquiv ((0 : Fin 5), (0 : Fin 256))) =
      if j = 0 then ((if g.val = 0 then 1 else if g.val = 256 then -1 else 0 : ℤ) : Fq) else 0 := by
    have a : (finProdFinEquiv ((0 : Fin 5), (0 : Fin 256))).divNat = 0 := by decide
    have b : (finProdFinEquiv ((0 : Fin 5), (0 : Fin 256))).modNat = 0 := by decide
    simp only [rot, scale, ringMul, unitAt, a, b, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rw [Finset.sum_eq_single 0 (fun x _ hx => by simp [hx]) (by simp)]
    by_cases h : j = 0
    · subst h; simp
    · simp [h, Ne.symm h]
  have := congrFun e (finProdFinEquiv ((0 : Fin 5), (0 : Fin 256)))
  simp only [offsetVec, Pi.add_apply, ev] at this
  revert this; decide +kernel
attribute [local irreducible] pick in
theorem can_relay' {msg : Bytes} {c : Config (MoulinUnaided.scheme caps)} (A : At (cmd msg) c 0 [] .init .empty (.init _)) :
    Can table (relay msg) c fun f c' => f = ⟨hold0, msg, sig0 0⟩ ∧
      ∃ v b B, At (cmd msg) c' 3 [(2, .release []), (0, .key key0)] (om msg (pick0 0) [.v v, .W 0]) b B := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .dw = 0 ∧ (0 : Val) .W = 0 := ⟨rfl, rfl, rfl⟩
  refine .bind (.bind ((can_keygen (one msg) rfl A).mono ?_))
  rintro _ c ⟨rfl, B, F, A⟩
  refine .bind ((can_name A 1 bat).mono fun _ _ A => .bind ((can_round (o := none) (l := []) (m' := bm []) (b' := prep1) (v := 0)
    (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (pair1 _ _) F rfl ?_).mono ?_))
  · simp only [cmd, Machine.step, Machine.start, stored_0, Option.elim]
    refine mem_fetch ?_ ?_ (mem_map batch0 (zero_batch _) rfl) ?_
    · rw [name1, prep0, name0]; simp [Prep.may, Prep.give, Prep.empty, bad, Task.S]
    · rw [name1, prep0, name0]; simp [Prep.give, Prep.empty]
    · rw [deliver1]; exact mem_of_eq (b₀ ..)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [z]
  refine .bind ((can_vow (one msg) A (pair1 _ _) F rfl rfl (b₁ ..) b₂).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((can_go (one msg) A (.inl ⟨rfl, rfl⟩) (mem_of_eq (b₃ _ _ p))).mono fun _ c ⟨_, A⟩ => .pure ?_)
  obtain ⟨r, hr, -, A'⟩ := can_go (n := 2) (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_of_eq (o₀ ..))
  rw [go, serve_map, serve_call, Core.fix_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have ran : y.1.isSome = true := by
    have lg := Core.fix_leaves table (step_log _ _ _ _ c) y hy
    cases e : y.1; swap; · rfl
    rw [e] at lg
    have := ((A.told.started 0 2 _).1 (show c.log.Started 0 2 _ from lg ▸ (A'.told.started 0 2 _).2 ⟨rfl, by decide, rfl⟩)).2.1
    omega
  refine .bind ⟨(true, y.2), ?_, ?_⟩
  · rw [asks, serve_map, serve_call, Core.fix_map]; exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, Prod.ext ran rfl⟩
  obtain ⟨s, F⟩ := sent_sum (B := (Board.act bad 0 (.follow 1) _).2) (pair1 (some (0, msg)) [load0]) (k := 25) (F.mono (by decide)) rfl 0
  refine .bind (.bind ((can_look A' _).mono ?_))
  rintro _ _ ⟨rfl, A⟩
  simp only [s, Option.join, Option.bind, id, Option.getD, z]
  obtain ⟨v, h⟩ := o₁ (prep1, 0) _ msg
  refine .bind ((can_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq h)).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [Field.of_self]
  refine .bind ((can_go (one msg) A (.inl ⟨rfl, rfl⟩) (mem_of_eq (o₂ ..))).mono fun _ _ ⟨_, A⟩ => ?_)
  refine .bind ((can_oracle _).mono ?_); rintro _ _ ⟨rfl, rfl⟩
  refine .bind ((can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).mono ?_); rintro _ _ ⟨-, rfl⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
  exact .pure (.pure ⟨rfl, _, _, _, A⟩)
theorem protects' {msg v} {w : Log (Released.scheme caps)} (T : Told (cmd msg) v 3 [(2, .release []), (0, .key key0)]) (h1 : Twin v w)
    (h2 : ∀ i n k, v.Noted i n (.key k) ↔ w.Noted i n (.key k)) : (Released.model caps).Protects w true hold0 := by
  have hon {c} (b : ¬ bad c) : (Released.model caps).Honest w hold0 c :=
    ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, q, _⟩ => b (T.corrupt ▸ h1.1 ▸ e ▸ q)⟩
  have few {P : ℕ → Prop} (no : ∀ c, ¬ P c) : ¬ (Released.model caps).Enough w hold0 P :=
    not_le.2 (bears fun x p => p.elim (fun p => (no x p).elim) fun p => by_contra fun b => p (hon b)).1
  have stay {new} : ¬ (Released.model caps).Agreed w true hold0 new := fun ⟨aux, a⟩ => few (fun c ⟨i, _, n, e⟩ => by
    have := ((T.started ..).1 (h1.2 ▸ e)).2.2; rcases n with _ | _ | _ | n <;> cases this) a
  refine ⟨.inr ⟨0, by decide, 0, rfl, 0, _, h1.2 ▸ (T.started ..).2 ⟨rfl, by decide, rfl⟩, (h2 ..).1 ((T.noted ..).2 ⟨rfl, by simp⟩)⟩,
    fun x r => ?_⟩
  obtain rfl : x = hold0 := by
    induction r with
    | first => rfl
    | next _ a ih => subst ih; exact absurd a stay
  exact bears fun c p => by_contra fun b => p (hon b)
theorem twin_wins (msg) : 0 < MoulinUnaided.Strong.forgery caps {1} (twin msg) := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) ?_ _ nofun
  obtain ⟨r, hr, e, v, b, B, A⟩ := can_relay' (msg := msg) (c := ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩)
    ⟨⟨funext fun i => by simp [Log.Corrupt, bad], fun _ _ _ => by simp [Log.Started], fun _ _ _ => by simp [Log.Noted]⟩, rfl, rfl⟩
  obtain ⟨w, m, h⟩ := lift (blind_relay msg) (w := ⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩)
    ⟨⟨funext fun i => by simp [Log.Corrupt], funext fun _ => funext fun _ => funext fun _ => by simp [Log.Started]⟩,
      fun _ _ _ => by simp [Log.Noted], fun _ _ _ => by simp [Log.Noted]⟩ r hr
  obtain ⟨r', hr', -, A'⟩ := can_go (n := 2) (one msg) A (.inl ⟨rfl, rfl⟩) (mem_of_eq (o₃ ..))
  rw [go, serve_map, serve_call, Core.fix_map] at hr'
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr'
  have same : Leaves (fun y => y.1 = none → y.2 = r.2) ((MoulinUnaided.model caps).answer (.step 0 2 (.inr (In.sum 0))) r.2) := by
    simp only [Model.answer]; split_ifs
    exacts [Core.leaves_seq _ fun _ => Core.leaves_seq _ fun _ => nofun, fun _ => rfl]
  obtain ⟨o, ho⟩ : ∃ o, y.1 = some o := by
    cases e : y.1; swap; · exact ⟨_, rfl⟩
    have s := Core.fix_leaves table same y hy e
    have := congrArg (·.runs 2) ((A.state.symm.trans (congrArg (·.state 0) s.symm)).trans A'.state)
    simp [om, Machine.set] at this
  have lg := Core.fix_leaves table (step_log (MoulinUnaided.model caps) 0 2 (.inr (In.sum 0)) r.2) y hy
  have tw := Core.fix_leaves table (twin_step caps h.1 (.step 0 2 (.inr (In.sum 0)))) y hy
  have rel : releases 2 (.inr (In.sum 0)) (r.2.state 0) = some (sig0 0).ct := by
    rw [A.state]; simp [releases, om, Machine.set, loaded_1, pick0, sig0]
  have keys : ∀ i n k, y.2.log.Noted i n (.key k) ↔ (grow (S := MoulinUnaided.scheme caps) (re := notes) r.2.state w (.step 0 2 (.inr (In.sum 0))) y.1).Noted i n (.key k) := by
    rw [lg, ho]
    exact fun j k y => noted_add.trans (((h.2.1 j k y).or (and_congr_right' (and_congr_right' key_mem.symm))).trans noted_add.symm)
  have P := protects' A'.told tw keys
  have ct : (sig0 0).ct = (sig0 1).ct := by simp only [sig0]
  have ne : ¬ sig0 0 = sig0 1 := fun q => differ (by simp only [sig0, Sig.mk.injEq] at q; exact q.2.1)
  refine mem_bind 0 zero_key ((Middle.fixed_bind' table _ _).symm ▸ (PMF.mem_support_bind_iff ..).2
    ⟨((⟨hold0, msg, sig0 0⟩, sig0 1), ⟨grow (S := MoulinUnaided.scheme caps) (re := notes) r.2.state w (.step 0 2 (.inr (In.sum 0))) y.1, y.2.state, y.2.shared⟩), ?_, ?_⟩)
  · show _ ∈ (fixed table ((twin msg ((), fun _ => none)).serve (Released.model caps).answer
      ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩)).support
    unfold twin
    rw [serve_seq]
    refine mem_then _ m ?_
    rw [serve_seq]
    erw [serve_call]
    rw [show (Released.model caps).answer (.step 0 2 (.inr (In.sum 0))) _ = _ from answer_renote caps h.1 (.step 0 2 (.inr (In.sum 0))), bind_map_left]
    refine mem_then y hy ?_
    rw [serve_pure, e, if_pos ⟨_, by rw [ho]; rfl, by simp [notes, rel]⟩]
    exact mem_pure _
  · refine mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, P⟩)) (mem_then _ (mem_pure _)
      (mem_then True (mem_of_eq (fixed_verify 1)) (mem_then _ (mem_pure _) (mem_true ⟨trivial, .inr ⟨trivial, ct, ne⟩⟩))))
/-- Control: the same run, with the one signature named twice. -/
def single (msg : Bytes) : Adversary (Released.scheme caps) (Forgery τ × Sig) := fun x => (fun o => (o.1, o.1.sig)) <$> twin msg x
def Zero {α : Type} : Relay α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Zero (k b)
  | .ask (.step i _ _) k => i = 0 ∧ ∀ r, Zero (k r)
  | .ask (.oracle _) k | .ask (.corrupt _) k | .ask (.ideal ..) k => ∀ r, Zero (k r)
theorem Zero.bind {α β : Type} {p : Relay α} {f : α → Relay β} (h : Zero p) (hf : ∀ a, Zero (f a)) : Zero (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | step i n y => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | _ => exact fun r => ih r (h r)
theorem zero_go {n x} : Zero (go n x) := ⟨rfl, fun _ => trivial⟩
theorem zero_round {n x p} : Zero (round n x p) := zero_go.bind fun _ _ => trivial
theorem zero_vow {n x p} : Zero (vow n x p) :=
  .bind zero_go fun _ => .bind (p := look _) (fun _ => trivial) fun _ => .bind zero_go fun _ => trivial
theorem zero_relay (msg) : Zero (relay msg) := by
  have nm (sid t) : Zero (name sid t) := fun _ => trivial
  have k : Zero keygen := .bind (nm _ _) fun _ => .bind zero_round fun _ => .bind zero_round fun _ =>
    .bind zero_vow fun _ => .bind zero_round fun _ => .bind zero_vow fun _ => .bind zero_go fun _ => trivial
  have b : Zero before := .bind k fun _ => .bind (nm _ _) fun _ => .bind zero_round fun _ => .bind zero_vow fun _ => .bind zero_go fun _ => trivial
  have a (key y) : Zero (after key y msg) := .bind (p := look _) (fun _ => trivial) fun _ => .bind zero_round fun _ =>
    .bind zero_go fun _ _ _ _ _ => trivial
  exact .bind b fun _ => .bind (p := asks _ _) ⟨rfl, fun _ => trivial⟩ fun _ => .bind (a _ _) fun _ => trivial
theorem keeps0 {α : Type} {p : Relay α} (z : Zero p) : ∀ c : Config (Released.scheme caps), (∀ i n x, c.log.Started i n x → i = 0) →
    Leaves (fun r => ∀ i n x, r.2.log.Started i n x → i = 0) ((p.via toLate).serve (Released.model caps).answer c) := by
  induction p with
  | ret a => exact fun c h => h
  | draw d k ih => exact fun c h b => ih b (z b) c h
  | ask x k ih =>
    intro c h
    have one (x' : Move (Released.scheme caps)) (k' : x'.Reply → Relay α)
        (st : Leaves (fun r => ∀ i n x, r.2.log.Started i n x → i = 0) ((Released.model caps).answer x' c))
        (ih : ∀ a c, (∀ i n x, c.log.Started i n x → i = 0) →
          Leaves (fun r => ∀ i n x, r.2.log.Started i n x → i = 0) (((k' a).via toLate).serve (Released.model caps).answer c)) :
        Leaves (fun r => ∀ i n x, r.2.log.Started i n x → i = 0)
          ((call x' >>= fun a => (k' a).via toLate).serve (Released.model caps).answer c) := by
      rw [serve_seq, serve_call]; exact Hop.leaves_bind st fun r q => ih r.1 r.2 q
    cases x with
    | step i n x =>
      refine one (.step i n x) k (leaves_imp (step_log (Released.model caps) i n x c) fun r e => ?_) fun a => ih a (z.2 a)
      rw [e]; rcases r.1 with _ | o
      exacts [h, fun j m y q => (started_add.1 q).elim (h _ _ _) fun q => q.1.trans z.1]
    | oracle y => exact one (.oracle y) k (leaves_imp (other_log (S := Released.scheme caps) caps (.oracle y) (by nofun) c) fun r e => e ▸ h) fun a => ih a (z a)
    | corrupt y => exact one (.corrupt y) k (leaves_imp (other_log (S := Released.scheme caps) caps (.corrupt y) (by nofun) c) fun r e => e ▸ h) fun a => ih a (z a)
    | ideal a y => exact one (.ideal a y) k (leaves_imp (other_log (S := Released.scheme caps) caps (.ideal a y) (by nofun) c) fun r e => e ▸ h) fun a => ih a (z a)
theorem leaves_and {Z α : Type} {V : Z → Type} {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw d k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem shape (msg) (c : Config (Released.scheme caps)) (co : c.log.Corrupt 1) :
    Leaves (fun r => r.2.log.Corrupt 1 ∧ r.1.msg = msg ∧ (r.1.origin.com.parties = ∅ ∨
      ∃ key, r.1.origin = ⟨key, com⟩ ∧ r.2.log.Started 0 2 (.sign (request key msg)))) (((relay msg).via toLate).serve (Released.model caps).answer c) := by
  simp only [relay, via_bind, serve_seq]
  refine Hop.leaves_bind (grows caps _ _) fun ⟨⟨key, y⟩, c⟩ g₁ => ?_
  simp only [asks, via_map, via_call, toLate, serve_map, bind_map_left]
  erw [serve_call]
  refine Hop.leaves_bind (step_log _ _ _ _ c) fun ⟨ran, c'⟩ lg => Hop.leaves_bind (grows caps _ _) fun ⟨sig, c''⟩ g₂ => ?_
  simp only [via_pure, serve_pure]
  cases ran with
  | none => exact ⟨g₂ _ (lg ▸ g₁ _ co), rfl, .inl rfl⟩
  | some o => exact ⟨g₂ _ (lg ▸ List.mem_cons_of_mem _ (g₁ _ co)), rfl, .inr ⟨key, rfl, o.1, o.2, g₂ _ (lg ▸ List.mem_cons_self)⟩⟩
theorem single_loses (msg) : MoulinUnaided.Strong.forgery caps {1} (single msg) = 0 := by
  rw [MoulinUnaided.Strong.forgery, Model.adv, Env.Pr, Env.law_random, lazy_never, ENNReal.toReal_zero]
  intro s
  show Leaves _ (((single msg ((), fun _ => none)).serve (Released.model caps).answer
    ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩) >>= fun r =>
      (Released.model caps).strong (MoulinUnaided.Strong.marking _) 4 r.1 r.2)
  simp only [single, twin, serve_map, serve_seq, bind_map_left, LawfulMonad.bind_assoc]
  refine Hop.leaves_bind (leaves_and (shape msg _ (by simp [Log.Corrupt])) (keeps0 (zero_relay msg) _ (by simp [Log.Started])))
    fun ⟨f, c⟩ ⟨⟨co, me, sh⟩, only⟩ => ?_
  erw [serve_call]
  refine Hop.leaves_bind (step_log _ _ _ _ c) fun ⟨r, c'⟩ lg => ?_
  simp only [serve_pure, pure_bind, Model.strong, Model.valid, MoulinUnaided.Strong.marking, LawfulMonad.bind_assoc]
  refine Core.leaves_seq _ fun _ => Core.leaves_seq _ fun _ => Core.leaves_seq _ fun _ => Core.leaves_seq _ fun ok ⟨⟨_, born, _⟩, new⟩ => ?_
  replace new := new.resolve_right fun q => q.2.2 trivial
  split_ifs at born new with hit
  swap; · obtain ⟨_, h, _⟩ := born.resolve_left id; cases h
  obtain ⟨o, ho, mem⟩ := hit
  cases ho
  rcases sh with e | ⟨key, e, st⟩
  · obtain ⟨_, h, _⟩ := born.resolve_left id; rw [e] at h; cases h
  obtain ⟨org, m', sig⟩ := f
  cases e; cases me
  have lg' : c'.log = c.log.add (.step 0 2 (.inr (In.sum 0)) o.1 o.2) := lg
  have rl : c'.log.Released sig.ct 0 (request key m') := ⟨0, rfl, 2, lg' ▸ started_add.2 (.inl st), lg' ▸ noted_add.2 (.inr ⟨rfl, rfl, mem⟩)⟩
  have bad' : ¬ (Released.model caps).Honest c'.log ⟨key, com⟩ 1 := fun q => q.2 ⟨1, rfl, lg' ▸ List.mem_cons_of_mem _ co, fun z => z.1⟩
  refine new _ .first ⟨request key m', ⟨rfl, rfl⟩, le_trans (by decide : 2 ≤ #({0, 1} : Finset ℕ)) (card_le_card fun j hj => ?_),
    fun j hj hon => ?_, fun _ j _ ⟨y, i, ei, n, q, _⟩ => ⟨?_, nofun⟩⟩
  · refine mem_filter.2 ⟨hj, ?_⟩
    rcases mem_insert.1 hj with rfl | e
    exacts [.inl rl, .inr (mem_singleton.1 e ▸ bad')]
  · rcases mem_insert.1 hj with rfl | e
    exacts [rl, (bad' (mem_singleton.1 e ▸ hon)).elim]
  · obtain rfl : i = 0 := (started_add.1 (lg' ▸ q)).elim (only _ _ _) fun q => q.1
    exact ei ▸ mem_insert_self _ _
/-- For this relay, beside one honest party of two: two signatures under the released commitment hash can win, by luck at the matrix 0 and
a constant hash, and the first alone never does. -/
def Counts : Prop := ∀ msg, 0 < MoulinUnaided.Strong.forgery caps {1} (twin msg) ∧ MoulinUnaided.Strong.forgery caps {1} (single msg) = 0
theorem counts : Counts := fun msg => ⟨twin_wins msg, single_loses msg⟩
end MoulinUnaided.Witness.Late
