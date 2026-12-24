import MoulinUnaided.Witness.Quantum
import MoulinUnaided.Proof.Released.Late
/-! # Late approval asks more than approval at the request

Two parties hold the key at `T = 2`, and party 1 is corrupt. The relay makes a key and a batch, has party 0 take a request and send
rounds 1 to 3, and then hands in a fixed signature on the message of that request. This reaches the late goal with a
positive chance, along one path on which the key and all masks are 0. It never reaches the goal that counts a message as
signed from the request on. -/
noncomputable section
namespace MoulinUnaided.Witness.Late
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Released
open IdealSigner (Oracle)

/-- The same move, in the scheme with late notes. -/
def toLate : (x : Move (MoulinUnaided.scheme caps)) → Prog (Move (Released.scheme caps)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := Released.scheme caps) z)
  | .step i n x => call (Move.step (S := Released.scheme caps) i n x)
  | .corrupt i => call (Move.corrupt (S := Released.scheme caps) i)
  | .ideal c x => call (Move.ideal (S := Released.scheme caps) c x)
/-- Key generation and a batch. -/
def before : Relay (Key × In) := do
  let (key, _) ← keygen; let t := Task.batch 0 ⟨key, com⟩ {0, 1} .small
  name 1 t
  let (_, d) ← round 1 (.inl (.other (.batch 1 0 {0, 1} .small))) ⟨1, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow 1 y ⟨1, t, none, [y]⟩; let _ ← go 1 (.inr .go)
  pure (key, y)
/-- The request to party 0, and whether the game let it run. -/
def asks (key : Key) (msg : Bytes) : Relay Bool :=
  Option.isSome <$> call (Move.step (S := MoulinUnaided.scheme caps) 0 2 (.inl (.sign (request key msg))))
/-- Rounds 2 and 3, and then a bet that `t₁ = 0`: a short `z` with no hints. -/
def after (key : Key) (y : In) (msg : Bytes) : Relay Sig := do
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} .small
  let w := (← look (.sum (Place.at ⟨1, t, some (0, msg), [y]⟩))).join.getD 0
  let (_, v) ← round 2 (.inr (.W (w .W))) ⟨1, t, some (0, msg), [.W (w .W), y]⟩
  let _ ← go 2 (.inr (.v (v .v)))
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let o ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨take 48 o, offsetVec 0, fun _ => false⟩
def relay (msg : Bytes) : Relay (Forgery τ) := do
  let (key, y) ← before; let ran ← asks key msg; let sig ← after key y msg
  pure ⟨⟨key, if ran then com else { com with parties := ∅ }⟩, msg, sig⟩
def early (msg : Bytes) : Adversary (Released.scheme caps) (Forgery τ) := fun _ => (relay msg).via toLate
/-- **A message that each honest signer took up and none released can carry a forgery**, by a relay that meets the premises
with four calls of the oracles and 26 other moves. Control: the same signature is no forgery where approval counts from the
request on. -/
def Separates : Prop := ∀ msg, Released.Within caps (early msg) 2 4 26 ∧ 0 < Released.forgery caps {1} (early msg) ∧
  (Released.model caps).adv (.random Oracle.law) {1} ((Released.model caps).unapproved 4) (early msg) = 0

/-! ## Logs grow -/
section
variable {O : Type} {R : O → Type} {S : Scheme τ O R}
theorem step_log (M : Model S) (i n x c) :
    Leaves (fun y => y.2.log = Option.elim y.1 c.log fun o => c.log.add (.step i n x o.1 o.2)) (M.answer (.step i n x) c) := by
  simp only [Model.answer]
  split_ifs
  exacts [Core.leaves_seq _ fun _ => Core.leaves_seq _ fun _ => rfl, rfl]
theorem other_log (Q) (x : Move S) (h : ∀ i n y, x ≠ .step i n y) (c) : Leaves (fun y => y.2.log = c.log) ((capped S Q).answer x c) := by
  cases x with
  | oracle z => exact fun _ => rfl
  | step i n x => exact (h _ _ _ rfl).elim
  | corrupt i => simp only [Model.answer, capped, Model.static, false_and, if_false]; rfl
  | ideal k y => simp only [Model.answer]; split_ifs; exacts [Core.leaves_map _ fun _ => rfl, rfl]
theorem grows {α : Type} (Q) (p : Prog (Move S) Move.Reply α) (c) :
    Leaves (fun r => ∀ e ∈ c.log.events, e ∈ r.2.log.events) (p.serve (capped S Q).answer c) := by
  induction p generalizing c with
  | ret a => exact fun _ => id
  | draw d k ih => exact fun b => ih b c
  | ask x k ih =>
    have : Leaves (fun r => ∀ e ∈ c.log.events, e ∈ r.2.log.events) ((capped S Q).answer x c) := by
      by_cases h : ∀ i n y, x ≠ .step i n y
      · exact leaves_imp (other_log Q x h c) fun r e => e ▸ fun _ => id
      push Not at h
      obtain ⟨i, n, y, rfl⟩ := h
      refine leaves_imp (step_log _ i n y c) fun r e => ?_
      rw [e]; cases r.1; exacts [fun _ => id, fun _ => List.mem_cons_of_mem _]
    exact Hop.leaves_bind this fun r q => leaves_imp (ih r.1 r.2) fun _ u e he => u e (q e he)
end

/-! ## A relay that reads no notes -/
def Blind {α : Type} : Relay α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Blind (k b)
  | .ask (.step _ _ y) k => (∀ σ, y ≠ .inr (.sum σ)) ∧ (∀ o l l', k (some (o, l)) = k (some (o, l'))) ∧ ∀ r, Blind (k r)
  | .ask (.oracle _) k | .ask (.corrupt _) k | .ask (.ideal ..) k => ∀ r, Blind (k r)
theorem Blind.bind {α β : Type} {p : Relay α} {f : α → Relay β} (h : Blind p) (hf : ∀ a, Blind (f a)) : Blind (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | step i n y => exact ⟨h.1, fun o l l' => congrArg (Prog.bind · f) (h.2.1 o l l'), fun r => ih r (h.2.2 r)⟩
    | _ => exact fun r => ih r (h r)
theorem blind_go {n x} (h : ∀ σ, x ≠ .inr (.sum σ)) : Blind (go n x) := ⟨h, fun _ _ _ => rfl, fun _ => trivial⟩
theorem blind_round {n x p} (h : ∀ σ, x ≠ .inr (.sum σ)) : Blind (round n x p) := (blind_go h).bind fun _ _ => trivial
theorem blind_vow {n x p} (h : ∀ σ, x ≠ .sum σ) : Blind (vow n x p) :=
  .bind (blind_go fun σ e => h σ (Sum.inr.inj e)) fun _ => .bind (p := look _) (fun _ => trivial) fun _ =>
    .bind (blind_go (by nofun)) fun _ => trivial
theorem blind_relay (msg) : Blind (relay msg) := by
  have nm (sid t) : Blind (name sid t) := fun _ => trivial
  have k : Blind keygen := .bind (nm _ _) fun _ => .bind (blind_round (by nofun)) fun _ => .bind (blind_round (by nofun)) fun _ =>
    .bind (blind_vow (by nofun)) fun _ => .bind (blind_round (by nofun)) fun _ => .bind (blind_vow (by nofun)) fun _ =>
    .bind (blind_go (by nofun)) fun _ => trivial
  have b : Blind before := .bind k fun _ => .bind (nm _ _) fun _ => .bind (blind_round (by nofun)) fun _ =>
    .bind (blind_vow (by nofun)) fun _ => .bind (blind_go (by nofun)) fun _ => trivial
  have a (key y) : Blind (after key y msg) := .bind (p := look _) (fun _ => trivial) fun _ => .bind (blind_round (by nofun)) fun _ =>
    .bind (blind_go (by nofun)) fun _ _ _ _ _ => trivial
  exact .bind b fun _ => .bind (p := asks _ _) ⟨nofun, fun _ _ _ => rfl, fun _ => trivial⟩ fun _ => .bind (a _ _) fun _ => trivial
/-- The late log has the starts and keys of the first one, and no release. -/
def Held (v : Log (MoulinUnaided.scheme caps)) (w : Log (Released.scheme caps)) : Prop :=
  Twin v w ∧ (∀ i n k, v.Noted i n (.key k) ↔ w.Noted i n (.key k)) ∧ ∀ i n y, ¬ w.Noted i n (.release y)
theorem lift {α : Type} {p : Relay α} (b : Blind p) : ∀ {c w}, Held c.log w → ∀ r ∈ (fixed table (p.serve (MoulinUnaided.model caps).answer c)).support,
    ∃ w', (r.1, (⟨w', r.2.state, r.2.shared⟩ : Config (Released.scheme caps))) ∈
      (fixed table ((p.via toLate).serve (Released.model caps).answer ⟨w, c.state, c.shared⟩)).support ∧ Held r.2.log w' := by
  induction p with
  | ret a => intro c w h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨w, mem_pure _, h⟩
  | draw d k ih =>
    intro c w h r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨w', m, h'⟩ := ih y (b y) h r hr
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨y, hy, m⟩, h'⟩
  | ask x k ih =>
    intro c w h r hr
    rw [show fixed table ((Prog.ask x k).serve _ c) = _ from Middle.fixed_bind' table ((MoulinUnaided.model caps).answer x c) _] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have one (x' : Move (Released.scheme caps)) (k : (un x').Reply → Relay α) (y) (hy : y ∈ (fixed table ((MoulinUnaided.model caps).answer (un x') c)).support)
        (k' : x'.Reply → Relay α) (e : k' (mend c.state x' y.1) = k y.1) {w'}
        (m : (r.1, (⟨w', r.2.state, r.2.shared⟩ : Config (Released.scheme caps))) ∈ (fixed table (((k y.1).via toLate).serve (Released.model caps).answer
          ⟨grow c.state w x' y.1, y.2.state, y.2.shared⟩)).support) :
        (r.1, (⟨w', r.2.state, r.2.shared⟩ : Config (Released.scheme caps))) ∈ (fixed table ((call x' >>= fun a => (k' a).via toLate).serve
          (Released.model caps).answer ⟨w, c.state, c.shared⟩)).support := by
      rw [serve_seq, serve_call, show (Released.model caps).answer x' _ = _ from answer_renote caps h.1 x', bind_map_left]
      exact mem_then y hy (by rw [e]; exact m)
    cases x with
    | step i n x =>
      have lg := Core.fix_leaves table (step_log _ i n x c) y hy
      have tw := Core.fix_leaves table (twin_step caps h.1 (.step i n x)) y hy
      have no : releases n x (c.state i) = none := by
        rcases x with _ | x; · rfl
        cases x <;> first | rfl | exact (b.1 _ rfl).elim
      have : Held y.2.log (grow c.state w (.step i n x) y.1) := by
        refine ⟨tw, ?_⟩
        rw [lg]
        rcases y.1 with _ | o
        · exact h.2
        exact ⟨fun j k y => noted_add.trans (((h.2.1 j k y).or (and_congr_right' (and_congr_right' key_mem.symm))).trans noted_add.symm),
          fun j k y q => (noted_add.1 q).elim (h.2.2 _ _ _) fun q => nomatch no.symm.trans (release_mem q.2.2)⟩
      obtain ⟨w', m, h'⟩ := ih y.1 (b.2.2 _) this r hr
      exact ⟨w', one (.step i n x) k y hy k (by rcases y.1 with _ | o; exacts [rfl, b.2.1 ..]) m, h'⟩
    | oracle z =>
      obtain ⟨w', m, h'⟩ := ih y.1 (b _) (w := w) (Core.fix_leaves table (other_log caps (.oracle z) (by nofun) c) y hy ▸ h) r hr
      exact ⟨w', one (.oracle z) k y hy k rfl m, h'⟩
    | corrupt z =>
      obtain ⟨w', m, h'⟩ := ih y.1 (b _) (w := w) (Core.fix_leaves table (other_log caps (.corrupt z) (by nofun) c) y hy ▸ h) r hr
      exact ⟨w', one (.corrupt z) k y hy k rfl m, h'⟩
    | ideal a z =>
      obtain ⟨w', m, h'⟩ := ih y.1 (b _) (w := w) (Core.fix_leaves table (other_log caps (.ideal a z) (by nofun) c) y hy ▸ h) r hr
      exact ⟨w', one (.ideal a z) k y hy k rfl m, h'⟩

/-! ## The path -/
attribute [local irreducible] pick in
theorem can_relay {msg : Bytes} {c : Config (MoulinUnaided.scheme caps)} (A : At (cmd msg) c 0 [] .init .empty (.init _)) :
    Can table (relay msg) c fun f c' => f = ⟨hold0, msg, sig0 0⟩ ∧ Told (cmd msg) c'.log 3 [(2, .release []), (0, .key key0)] := by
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
  exact .pure (.pure ⟨rfl, A.told⟩)
theorem wins {msg v w} (T : Told (cmd msg) v 3 [(2, .release []), (0, .key key0)]) (h : Held v w) :
    (Released.model caps).Protects w true hold0 ∧ ∀ y, (Released.model caps).New w (w.Released y) true 4 ⟨hold0, msg, sig0 0⟩ := by
  have hon {c} (b : ¬ bad c) : (Released.model caps).Honest w hold0 c :=
    ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, q, _⟩ => b (T.corrupt ▸ h.1.1 ▸ e ▸ q)⟩
  have few {P : ℕ → Prop} (no : ∀ c, ¬ P c) : ¬ (Released.model caps).Enough w hold0 P :=
    not_le.2 (bears fun x p => p.elim (fun p => (no x p).elim) fun p => by_contra fun b => p (hon b)).1
  have stay {new} : ¬ (Released.model caps).Agreed w true hold0 new := fun ⟨aux, a⟩ => few (fun c ⟨i, _, n, e⟩ => by
    have := ((T.started ..).1 (h.1.2 ▸ e)).2.2; rcases n with _ | _ | _ | n <;> cases this) a
  refine ⟨⟨.inr ⟨0, by decide, 0, rfl, 0, _, h.1.2 ▸ (T.started ..).2 ⟨rfl, by decide, rfl⟩, (h.2.1 ..).1 ((T.noted ..).2 ⟨rfl, by simp⟩)⟩,
    fun x r => ?_⟩, fun y x l t => ?_⟩
  · obtain rfl : x = hold0 := by
      induction r with
      | first => rfl
      | next _ a ih => subst ih; exact absurd a stay
    exact bears fun c p => by_contra fun b => p (hon b)
  · obtain rfl : x = hold0 := by
      clear t
      induction l with
      | first => rfl
      | next _ a _ _ ih => subst ih; exact absurd a stay
    obtain ⟨r, -, e, -⟩ := t
    exact few (fun c ⟨_, _, _, _, q⟩ => h.2.2 _ _ _ q) e
theorem lazy_never {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {p : Prog Z V Prop} (h : Leaves (¬ ·) p) (T) : lazy ν p T True = 0 := by
  induction p generalizing T with
  | ret a => exact PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
  | draw q k ih => exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero_of_right _ (ih b (h b) T)
  | ask z k ih =>
    unfold lazy
    split
    exacts [ih _ (h _) T, ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero_of_right _ (ih b (h b) _)]
open Prog.Calls in
theorem calls_early {c : Move (Released.scheme caps) → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a)
    (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b) (msg i) : (early msg i).Calls c (4 * a + 26 * b) := by
  let c' : Move (MoulinUnaided.scheme caps) → Bool
    | .oracle z => c (.oracle z) | .step i n x => c (.step i n x) | .corrupt i => c (.corrupt i) | .ideal k y => c (.ideal k y)
  have hb' (y : Move (MoulinUnaided.scheme caps)) (h : y.isOracle = false) : (c' y).toNat ≤ b := by
    cases y <;> first | exact hb _ rfl | cases h
  have m (y) (h : y.isOracle = false) : (Common.call y : Relay _).Calls c' b := (Prog.Calls.call _).mono (hb' y h)
  have o (z) : (oracle z).Calls c' a := (Prog.Calls.call _).mono (ha z)
  have g (n x) : (go n x).Calls c' b := (m _ rfl).map
  have l (y) : (look y).Calls c' b := m _ rfl
  have r (n x p) : (round n x p).Calls c' (2 * b) := bind_le (g n x) (fun _ => bind_le (l _) (fun _ => pure _ 0) le_rfl) (by omega)
  have v (n x p) : (vow n x p).Calls c' (3 * b) :=
    bind_le (g n _) (fun _ => bind_le (l _) (fun _ => bind_le (g n _) (fun _ => pure _ 0) le_rfl) le_rfl) (by omega)
  have one : before.Calls c' (21 * b) := bind_le (Quantum.Witness.calls_keygen hb') (fun _ => bind_le (m _ rfl).map (fun _ => bind_le (r ..)
    (fun _ => bind_le (v ..) (fun _ => bind_le (g ..) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) (by omega)
  have two (key y) : (after key y msg).Calls c' (4 * a + 4 * b) := bind_le (l _) (fun _ => bind_le (r ..) (fun _ => bind_le (g ..)
    (fun _ => bind_le (o _) (fun _ => bind_le (a := a + a) (bind_le (o _) (fun _ => bind_le (o _) (fun _ => pure _ 0) le_rfl) (by omega))
      (fun _ => bind_le (o _) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (by omega)
  refine (Prog.Calls.via (o := c') (k := 1) (fun x => ?_) (bind_le one (fun _ => bind_le (m _ rfl).map
    (fun _ => bind_le (two ..) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl)).mono (by omega)
  cases x <;> exact (Prog.Calls.call _).mono (one_mul _).ge
theorem separates : Separates := fun msg => by
  refine ⟨⟨rfl, ⟨by decide, by decide, by norm_num, by norm_num⟩,
    fun i => (calls_early (a := 1) (b := 0) (fun _ => le_rfl) (fun y h => by simp [h]) msg i).law,
    fun i => (calls_early (a := 0) (b := 1) (fun _ => le_rfl) (fun y _ => Bool.toNat_le _) msg i).law, by norm_num⟩, ?_, ?_⟩
  · refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
    rw [Env.law_random]
    refine mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) ?_ _ nofun
    obtain ⟨r, hr, e, T⟩ := can_relay (msg := msg) (c := ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩)
      ⟨⟨funext fun i => by simp [Log.Corrupt, bad], fun _ _ _ => by simp [Log.Started], fun _ _ _ => by simp [Log.Noted]⟩, rfl, rfl⟩
    obtain ⟨w, m, h⟩ := lift (blind_relay msg) (w := ⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩)
      ⟨⟨funext fun i => by simp [Log.Corrupt], funext fun _ => funext fun _ => funext fun _ => by simp [Log.Started]⟩,
        fun _ _ _ => by simp [Log.Noted], fun _ _ _ => by simp [Log.Noted]⟩ r hr
    refine mem_bind 0 zero_key ((Middle.fixed_bind' table _ _).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, m, ?_⟩)
    rw [e]
    exact mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, (wins T h).1⟩)) (mem_true ⟨trivial, (wins T h).2⟩)
  · rw [Model.adv, Env.Pr, Env.law_random, lazy_never, ENNReal.toReal_zero]
    intro s
    show Leaves _ ((((relay msg).via toLate).serve (Released.model caps).answer
      ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩) >>= fun r => (Released.model caps).unapproved 4 r.1 r.2)
    simp only [relay, via_bind, serve_seq, LawfulMonad.bind_assoc]
    refine Hop.leaves_bind (grows caps _ _) fun ⟨⟨key, y⟩, c⟩ g₁ => ?_
    simp only [asks, via_map, via_call, toLate, serve_map, bind_map_left]
    erw [serve_call]
    refine Hop.leaves_bind (step_log _ _ _ _ c) fun ⟨ran, c'⟩ lg => Hop.leaves_bind (grows caps _ _) fun ⟨sig, c''⟩ g₂ => ?_
    simp only [via_pure, serve_pure, pure_bind, Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc]
    refine Core.leaves_seq _ fun _ => Core.leaves_seq _ fun ok ⟨⟨_, born, _⟩, new⟩ => ?_
    cases ran with
    | none => obtain ⟨_, h, _⟩ := born.resolve_left id; cases h
    | some o =>
      have co : c''.log.Corrupt 1 := g₂ _ (lg ▸ List.mem_cons_of_mem _ (g₁ _ (by simp)))
      have st : c''.log.Approved 0 (request key msg) := ⟨0, rfl, 2, o.1, o.2, g₂ _ (lg ▸ List.mem_cons_self)⟩
      have bad' : ¬ (Released.model caps).Honest c''.log ⟨key, com⟩ 1 := fun q => q.2 ⟨1, rfl, co, fun z => z.1⟩
      refine new _ .first ⟨request key msg, ⟨rfl, rfl⟩, le_trans (by decide : 2 ≤ #({0, 1} : Finset ℕ)) (card_le_card fun j hj => ?_),
        fun j hj hon => ?_, nofun⟩
      · refine mem_filter.2 ⟨hj, ?_⟩
        rcases mem_insert.1 hj with rfl | e
        exacts [.inl st, .inr (mem_singleton.1 e ▸ bad')]
      · rcases mem_insert.1 hj with rfl | e
        exacts [st, (bad' (mem_singleton.1 e ▸ hon)).elim]
end MoulinUnaided.Witness.Late
