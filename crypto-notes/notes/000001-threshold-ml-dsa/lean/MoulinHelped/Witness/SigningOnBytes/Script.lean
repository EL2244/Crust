import MoulinHelped.Witness.Correct.Full
import MoulinHelped.Witness.OnBytes.RunScriptKey
import MoulinHelped.Witness.SigningOnBytes.Steps
open MoulinMajority MoulinHelped.ByteBlame MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Witness MoulinHelped.ByteMove.Run.Script
open MoulinHelped.Witness.More (fineTable key_zero_tags batch_full)
open MoulinHelped.ByteMove.Run.OnBytes (Sup sup_bind sup_pure sup_settle sup_enter)

structure Full (S : Sc) (q₀ : Sit → PostCommit Tri (Option ReadyBatch)) : Prop where
  (early : Early' S.t S.T 0 S.B S.κ) (late : Late' S.t S.g S.B S.own q₀ S.N S.A S.q) (kind : Kind S.t) (pos : 0 < S.N) (zero : S.sto ≠ some 0)
  keeps : ∀ j, (S.fin j).isSome → j ∈ S.t.signers
  ends : ∀ j, S.q S.N j = .done (S.fin j) ∨ S.fin j = none ∧ S.q S.N j = .fail
  stores : ∀ j, ∀ n ≤ S.N, if S.sto = some n then ∃ sh, stores (S.A n j) = [(S.key, sh)] ∧ sh (S.own j) = S.v j else stores (S.A n j) = []
def Sc.on (S : Sc) (p : ℕ → Sit → PreCommit Tri (PrepResult Tri)) (r : ℕ → Broadcast Tri) (before : List (SessionId Tri × (Sit → OutputShares))) (len : ℕ) : Sc :=
  { S with p := p, r := r, before := before, len := len }
theorem Full.ok {S : Sc} {q₀} (F : Full S q₀) : ∃ p, ∀ r before len, (∀ n, Fits S.t (at' S.t n) (S.B n) (r n)) →
    before.lookup (S.on p r before len).I = none → (∀ j s of, (S.on p r before len).Recs s → (before = [] → of = 0) →
      State.enter (OnBytes.wideAt (S.wd j)) ⟨j, ⟨S.t, (S.on p r before len).past (passAt S.t)⟩, before.length, of, (S.κ j).revealed, outOf S.t S.T 0 S.B S.κ j⟩ s =
      State.settle (OnBytes.wideAt (S.wd j)) s.runs.length (q₀ j) { s with runs := s.runs ++ [(S.on p r before len).start j] }) →
    (S.on p r before len).Ok := by
  obtain ⟨⟨pl, -, p, e, p0, pd, pe⟩, ⟨l0, e', ll⟩, k, pos, zero, kp, ends, st⟩ := F
  refine ⟨p, fun r before len fits new en => ⟨pl, p0, pd, ?_, k.k, pos, new, zero, k.side, kp, fun n hn j => ?_, fun j s f k of a b c => ?_,
    fun n hn j => ?_, fun n hn j m k a => ?_, ends, st⟩⟩
  · show 3 ≤ passAt S.t
    rcases k with e | ⟨_, _, e⟩ <;> rw [e]
    exacts [by decide, show 3 ≤ 17 by decide]
  · obtain ⟨m, k, a, b, c, d, f⟩ := pe n hn j
    exact ⟨m, k, a, b, c, fun u => (congrFun (fits n).2.1 j).trans (d.2.1 u), f _ (fits n)⟩
  · erw [en j s of b c]
    rw [OnBytes.settle_wide]
    exact sup_settle (a := (S.on p r before len).start j) (by simp) ((l0 j).trans (congrArg (Prod.mk _) a))
  · obtain ⟨m, k, a, b, -⟩ := ll n hn j; exact ⟨m, k, a, b⟩
  · obtain ⟨m', k', a', -, c, d⟩ := ll n hn j
    cases a.symm.trans a'
    have : (r (passAt S.t + n)).list = _ := (fits _).2.1
    have e : (S.on p r before len).r (passAt (S.on p r before len).t + n) = r (passAt S.t + n) := rfl
    rw [e, this]
    exact ⟨c.2.1, d _ (fits _)⟩

theorem tb_keeps (key : KeyInfo) : (tb key).signers = univ := filter_true_of_mem fun j _ => by revert j; decide
theorem key_full : ∃ (S : Sc) (rid : Dig), S.g = fineTable ∧ S.t = .keygen 0 ∧ S.N = 9 ∧ S.sto = some 8 ∧
    Full S (fun j => (fun _ => none) <$> keygenFinish (.keygen 0) j rid 0 0) ∧ (∀ j, S.own j = outOf S.t S.T 0 S.B S.κ j + Pi.single .wideMask (S.wd j)) ∧
    (∀ j, S.wd j ∈ (fixed fineTable drawWideMask).support) ∧ S.key.committee = 0 ∧ S.key.t = 0 ∧
    (∃ c : ℕ → Vals, (cut (2944, 1280) (c 0) = 0 ∧ TrueTags (c 0)) ∧ ∀ j, S.v j = curve 1 c (Tri.point j)) ∧ ∀ j, ∃ n ≤ 9, Ask.report S.key ∈ S.A n j := by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT0, Ky, hK0, hKy⟩ := key_zero_tags fineTable fun _ _ _ _ => rfl
  set g := fineTable
  have k : Kind (.keygen 0) := .inl rfl
  have s₀ : Sit := ⟨0, by decide⟩
  have aud : (r 2).audited = ∅ := by
    have a := done_at k (he.done s₀); rw [List.length_map, L_length] at a
    obtain ⟨m, f, e, -⟩ := he.calm.fly 3 (lt_of_lt_of_le (by decide) a) s₀ (k.old ▸ mem_univ _)
    obtain ⟨σ, st, -⟩ := (member_fly k.k).1 ⟨f, e⟩
    have sq : (Task.keygen 0 : Task Tri).plan.Squared (.keygen 0) (V (.keygen 0) T δ r 2).broadcast := by
      by_contra c
      have : _ = _ := st
      simp only [L_succ, show L (.keygen 0) T δ r 0 = [] from rfl, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Plan.stage,
        k.new, if_true, Plan.engineStage, if_neg c] at this
      cases this
    exact card_eq_zero.1 sq.2.1
  set q₀ := keyQ (.keygen 0) (D (.keygen 0) T δ r N)
  set own := keepK T δ r N κ wd
  let B := wholeB (.keygen 0) (earlyB (.keygen 0) T δ r) (lateB g (.keygen 0) own q₀)
  have b1 : B 1 = earlyB (.keygen 0) T δ r 1 := whole_early 1 (by decide)
  have d0 : dithOf (.keygen 0 : Task Tri) δ = 0 := by funext j; simp [dithOf, Task.attempts]
  obtain ⟨-, early⟩ := Script.early_of k (B := B) he.dith he.calm he.done ⟨aud, .inl rfl⟩ whole_early
  have eo : (fun j => outOf (.keygen 0) (plainOf T) 0 B κ j + Pi.single .wideMask (wd j)) = own := funext fun j => by
    rw [← d0, ← entry_out k b1 he.long he.done j]; rfl
  have part (j) (x : Output) (a : x ≠ .pad) (b : x ≠ .wideMask) : own j x = (κ j).out j (own' (.keygen 0) T δ j) x := by
    rw [← eo, ← d0]; simp only [out_eq k b1 (he.done j), Pi.add_apply, Pi.single_eq_of_ne a, Pi.single_eq_of_ne b, add_zero]
  have w (j) : Wk (Tight (.keygen 0) j (own j)) 8 (fun _ _ => True) (q₀ j) 0 := wk_keying (by
    obtain ⟨_, _, -, u, -⟩ := fol_done (member_shape k.ok (by rw [k.old]; exact mem_union_left _ (mem_univ j))) (he.done j)
    rw [part j .seedCoin nofun nofun]; exact van_of_cut (u _)) _
  let v (j) := shareOf (firstLate g (.keygen 0) univ own (D (.keygen 0) T δ r N)) (own j)
  refine ⟨⟨g, .keygen 0, plainOf T, B, wd, key, v, κ, own, 9, fun n j => (lateAt g (.keygen 0) univ own q₀ n j).1, lq g (.keygen 0) univ own q₀, fun _ _ => .fail,
    fun _ => none, r, [], 0, some 8⟩, ((D (.keygen 0) T δ r N).reply 1).sid, rfl, rfl, rfl, rfl,
    ⟨d0 ▸ early, Script.late_of k hl.calm le_rfl w whole_late, k, Nat.succ_pos 8, by simp, nofun, fun j => ?_, fun j n u => ?_⟩,
    fun j => (congrFun eo j).symm, hl.wide, hl.home, hT0, ⟨Ky, hK0, hKy⟩, hl.report⟩
  · have hk := kinds_lq (.keygen 0) g univ own (D (.keygen 0) T δ r N) 9 j
    have hd := dones_lq (.keygen 0) g univ own q₀ (P := (· = none)) (fun j => Dones.map (P := (· = none)) (fun _ => none) (fun _ => rfl) _) 9 j
    show lq g (.keygen 0) univ own q₀ 9 j = _ ∨ _ ∧ lq g (.keygen 0) univ own q₀ 9 j = _
    cases h : lq g (.keygen 0) univ own q₀ 9 j with
    | done b => rw [h] at hd; exact .inl (congrArg _ hd)
    | fail => exact .inr ⟨rfl, rfl⟩
    | send f k => rw [h] at hk; obtain ⟨_, _, _, e, -⟩ := hk; cases e
    | ask x k => exact (hl.calm.noask 9 le_rfl j (mem_univ _) x k h).elim
  · split_ifs with c
    · obtain rfl : 8 = n := Option.some.inj c
      obtain ⟨n, le, sh, mem⟩ := hl.store j
      have mem' : (key, sh) ∈ stores (lateAt g (.keygen 0) univ own q₀ n j).1 := List.mem_filterMap.2 ⟨_, mem, rfl⟩
      rcases (walk_at hl.calm (w j) n le).2 with e | ⟨rfl, x, m, f, e, e'⟩ <;> rw [e] at mem'
      · cases mem'
      · exact ⟨sh, by rw [e, List.mem_singleton.1 mem'], by rw [store_share _ _ _ _ _ mem]⟩
    · exact (walk_at hl.calm (w j) n u).2.resolve_right fun e => c (e.1 ▸ rfl)

theorem quiet_of {t : Task Tri} (ok : t.Ok) (hn : t.receivers = ∅) (hk : t.slots = 0) {T r} {B : ℕ → Sit → Message Tri} (hP : More.Plain T)
    (h2 : B 2 = earlyB t T (fun _ => 0) r 2) {j} (al : Road.Sight.Alike t j (ownOf t (plainOf T) 0 B j) (own' t T (fun _ => 0) j)) (n) :
    ((B 2 j).toCoordinator n).2 = 0 ∧ t.plan.additiveShare t j (ownOf t (plainOf T) 0 B j) n = 0 := by
  constructor
  · have e : Witness.after t j (L t T (fun _ => 0) r 2) = t.plan.engine t j := by
      rw [Witness.after, member_plain hk]; exact (PartySteps.after_nil _).trans (if_pos hn)
    rw [h2, earlyB, nextBody, e]
    exact congrArg (fun v : Vals => (v n).2) (hP.field t j hk)
  · rw [Plan.additiveShare, Plan.weightedMask, Road.Sight.cx_eq (trio_ok 1) ok al, Road.Sight.round_eq (trio_ok 1) ok al, Plan.cx_plain hk, hP.kept,
      smul_zero, hP.pad]
    simp
theorem signs_zero {G : Setup} {v : Correct.Phase G} {z : GameState G} {A a o p} {σ : Sig} (w : z.2.Consistent A v.key 0) (p0 : v.pub = 0)
    (n0 : ∀ k, (secretOf v.d.task.parties v.d.task.f o (.nonce v.τ) k).2 = 0) (e : ∀ k, σ.z k = Correct.offset p.k k) : v.Signs z A a o p σ True := by
  refine ⟨0, w, funext fun k => ?_, fun _ => trivial⟩
  rw [e, show modq (0 : Pair).1 = 0 from funext fun _ => Int.cast_zero, Chain.scale_right, Correct.Phase.y, p0]
  simp [both, n0]
theorem batch_run (key : KeyInfo) (v : Sit → Vals) (home : key.committee = 0) {c : ℕ → Vals} (hc : ∀ j, v j = curve 1 c (Tri.point j)) :
    ∃ (S : Sc) (κ : PrepResult Tri) (p : Sit → ReadyBatch) (x : ℕ → Moulin.Fp), S.g = fineTable ∧ S.t = tb key ∧ S.N = 2 ∧ S.sto = none ∧ S.key = key ∧ S.v = v ∧
    S.wd = 0 ∧ S.κ = (fun _ => κ) ∧ S.fin = (fun j => some (p j)) ∧ Full S (fun j => some <$> openMaskedKey (tb key) j key 0 κ.revealed) ∧
    (∀ j, S.own j = update (outOf S.t S.T 0 S.B S.κ j) .key (cut (2944, 1280) (v j))) ∧ κ.revealed 0 = some x ∧ (∀ g < 2816, x g = 0) ∧ More.Lined S.own ∧ S.Quiet ∧
    (∀ j k, (S.own j (.nonce 0) k).2 = 0) ∧ ((∀ i j, S.T i j .online = 0) ∧ ∀ j, S.own j .macKeys = 0 ∧ S.own j (.nonce 0) = 0 ∧ S.own j .pad = 0) ∧
    ∀ j, (p j).key = key ∧ (p j).A = 0 ∧ (p j).image 0 ≠ none ∧ ∀ i, (p j).maskedKey = (p i).maskedKey := by
  obtain ⟨T, N, κ₀, x, hP, he, -, hx, hx0, ⟨K, hK, rest⟩, hq0, hz⟩ := batch_full key home
  set g := fineTable
  let δ : Row → ℕ → Pair := fun _ => 0
  let κ : Sit → PrepResult Tri := fun _ => κ₀
  have k : Kind (tb key) := .inr ⟨key, home, rfl⟩
  let s : State Tri := { GameState.init.2 with stored := (List.finRange Tri.n).map fun j : Sit => (j, key, v j) }
  have mem (j x) : (j, key, x) ∈ s.stored ↔ x = v j :=
    ⟨fun m => by obtain ⟨i, -, e⟩ := List.mem_map.1 m; cases e; rfl, fun e => e ▸ List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩
  have base : BatchBase (World.empty, (s, false)) key :=
    ⟨home, ⟨c, fun j _ x m => ((mem j x).1 m).trans (hc j)⟩, fun j _ => ⟨_, (mem j _).2 rfl⟩, by simp [World.empty]⟩
  have share (j) : (s.share (tb key) j).getD 0 = v j := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, (mem j _).2 rfl, by simp⟩ :
      (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have := List.find?_some hy
    obtain ⟨a, b⟩ := of_decide_eq_true this
    simp only [State.share, Task.parties, mem_univ, if_true, hy, Option.map_some, Option.getD_some]
    exact (mem j _).1 (by rw [← a, ← b]; exact List.mem_of_find?_eq_some hy)
  have hl : BatchLate g key T δ batchReplies N κ [] s 2 := batch_late_of fun n u j => by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨F, K, e, -⟩ := batchQ_shape (tb key) key (D (tb key) T δ batchReplies N) (κ j).revealed j
      rw [lq_zero_of_fly g _ _ _ (fun j => batchQ (tb key) key (D (tb key) T δ batchReplies N) (κ j).revealed j) e]; nofun
    · obtain ⟨A, one⟩ := load_one planned g key World.empty s base T δ N κ he
      obtain ⟨_, _, -, -, e, -⟩ := one j
      exact fun u => by cases e.symm.trans u
    · exact load_two planned g key World.empty s base T δ N κ he j
  set own := keepB T δ batchReplies univ key 4 [] (N - 1) κ s
  set q₀ := fun j => batchQ (tb key) key (D (tb key) T δ batchReplies N) (κ j).revealed j
  let B := wholeB (tb key) (earlyB (tb key) T δ batchReplies) (lateB g (tb key) own q₀)
  obtain ⟨hN, early⟩ := Script.early_of k (B := B) he.dith he.calm he.done ⟨rfl, .inr rfl⟩ whole_early
  have d0 : dithOf (tb key) δ = 0 := by funext j; simp [dithOf, δ]
  have eo (j) : own j = Function.update (outOf (tb key) (plainOf T) 0 B κ j) .key (cut (2944, 1280) (v j)) := by
    rw [← d0, ← entry_out k (whole_early 1 (by show 1 < 17; decide)) he.long he.done j, ← share]; rfl
  have word : ((D (tb key) T δ batchReplies N).reply 4).word = 0 := by
    have e := replies_get (tb key) (own' (tb key) T δ) batchReplies (show 3 < N by rw [hN]; show 3 < 17; decide)
    simp only [Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
  have eq : (fun j => some <$> openMaskedKey (tb key) j key 0 κ₀.revealed) = q₀ := by funext j; simp only [q₀, batchQ, word, κ]
  have w (j) : Wk (Tight (tb key) j (own j)) 9 (fun p _ => ∀ q ∈ p, q.key = key) (q₀ j) 0 := wk_loading home _ _
  choose p hp using hl.ends
  have fld (j) (x : Output) (a : x ≠ .key) (b : x ≠ .pad) : own j x = κ₀.out j (own' (tb key) T δ j) x := keepB_field he (by simp) s j x a b
  have lt := Script.late_of k (B := B) hl.calm le_rfl w whole_late
  refine ⟨⟨g, tb key, plainOf T, B, 0, key, v, κ, own, 2, fun n j => (lateAt g (tb key) univ own q₀ n j).1, lq g (tb key) univ own q₀, fun _ _ => .fail,
    fun j => some (p j), batchReplies, [], 0, none⟩, κ₀, p, x, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨d0 ▸ early, by rw [eq]; exact lt, k, Nat.succ_pos 1, by simp, fun j _ => (tb_keeps key) ▸ mem_univ j, fun j => .inl (hp j), fun j n u => ?_⟩, eo, hx, hx0,
    ⟨K, fun j x u => (fld j x (by rcases u with rfl | rfl | rfl <;> simp) (by rcases u with rfl | rfl | rfl <;> simp)).trans (hK j x u), rest⟩,
    fun j => quiet_of (t := tb key) (B := B) k.ok rfl rfl hP (whole_early 2 (show 2 < 17 by decide))
      (d0 ▸ alike_own k (B := B) (whole_early 1 (show 1 < 17 by decide)) j),
    fun j k => (congrArg (fun v => (v k).2) (fld j (.nonce 0) (by simp) (by simp))).trans (hq0 j k),
    ⟨fun i j => funext fun k => by simp only [plainOf, hP i j .online (by simp) (by simp), Pi.zero_apply, ite_self], fun j =>
      ⟨(fld j _ (by simp) (by simp)).trans (hz j).1, (fld j _ (by simp) (by simp)).trans (hz j).2.1, ?_⟩⟩, fun j => ?_⟩
  · rw [if_neg (by simp)]; exact (walk_at hl.calm (w j) n u).2.resolve_right fun c => by have : n ≤ 2 := u; omega
  · have hN : N - 1 + 1 = N := by have := he.long; omega
    simp only [own, keepB, entryAt, hN, own_ge_two (tb key) T δ batchReplies rfl he.long j, passed_zero (P := []) (by simp)]
    simp [κ, δ, (hz j).2.2.2, Fast.Witness.plain_late hP]
  · have := (walk_at hl.calm (w j) 2 le_rfl).1
    rw [hp j] at this
    obtain ⟨a, b⟩ := pool_shown g base he j (hp j)
    cases this with | done u => exact ⟨u _ rfl, a, b 0 (by rw [show (κ j).revealed 0 = _ from hx]; rfl), fun i => More.pool_d g base he j i (hp j) (hp i)⟩
end MoulinHelped.ByteMove.Run.Sign
