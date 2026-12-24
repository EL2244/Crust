import MoulinHelped.Witness.NonzeroKey.Ready
import MoulinHelped.Witness.SigningOnBytes.Script
open Common MoulinMajority MoulinHelped.ByteBlame MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign.Keyed
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Witness MoulinHelped.ByteMove.Run.Script
open MoulinHelped.Witness.Keyed (load_d)

theorem key_at {g : Oracles} {T δ r N κ wd key} (he : KeyEarly T δ r N κ) (hl : KeyLate g T δ r N κ wd 9 key) {c : ℕ → Vals}
    (hc : ∀ j, shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd j) = curve 1 c (Tri.point j)) :
    ∃ S : Sc, S.g = g ∧ S.t = .keygen 0 ∧ S.N = 9 ∧ S.sto = some 8 ∧
    Full S (fun j => (fun _ => none) <$> keygenFinish (.keygen 0) j (r 0).sid 0 0) ∧ (∀ j, S.own j = outOf S.t S.T 0 S.B S.κ j + Pi.single .wideMask (S.wd j)) ∧
    (∀ j, S.wd j ∈ (fixed g drawWideMask).support) ∧ S.key = key ∧ (∀ j, S.v j = curve 1 c (Tri.point j)) ∧ ∀ j, ∃ n ≤ 9, Ask.report S.key ∈ S.A n j := by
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
  have rid : ((D (.keygen 0) T δ r N).reply 1).sid = (r 0).sid := by
    have e := replies_get (.keygen 0) (own' (.keygen 0) T δ) r (show 0 < N by have := he.long; omega)
    simp only [Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 1 - 1 = 0 from rfl, e]; rfl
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
    fun _ => none, r, [], 0, some 8⟩, rfl, rfl, rfl, rfl,
    ⟨d0 ▸ early, rid ▸ Script.late_of k hl.calm le_rfl w whole_late, k, Nat.succ_pos 8, by simp, nofun, fun j => ?_, fun j n u => ?_⟩,
    fun j => (congrFun eo j).symm, hl.wide, rfl, hc, hl.report⟩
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
theorem told_at {t : Task Tri} (hn : t.receivers = ∅) (hk : t.slots = 0) (T δ r j) : (earlyB t T δ r 2 j).toCoordinator = t.plan.roundingMessage t j (own' t T δ j) := by
  have e : Witness.after t j (L t T δ r 2) = t.plan.engine t j := by
    rw [Witness.after, member_plain hk]; exact (PartySteps.after_nil _).trans (if_pos hn)
  rw [earlyB, nextBody, e]; rfl
structure Tied (g : Oracles) (key : KeyInfo) (T : Table Tri) (κ : PrepResult Tri) (T' : Table Tri) (B : ℕ → Sit → Message Tri) (own : Sit → OutputShares) (p : Sit → ReadyBatch) : Prop where
  out : ∀ j x, x ≠ .key → x ≠ .pad → own j x = κ.out j (own' (tb key) T (fun _ => 0) j) x
  field : ∀ j, (B 2 j).toCoordinator = (tb key).plan.roundingMessage (tb key) j (own' (tb key) T (fun _ => 0) j)
  share : ∀ j n, (tb key).plan.additiveShare (tb key) j (Run.ownOf (tb key) T' 0 B j) n = (tb key).plan.additiveShare (tb key) j (own' (tb key) T (fun _ => 0) j) n
  pool : ∀ j, (p j).key = key ∧ (p j).A = g (.a key.rho) ∧ (p j).image = fun τ => (κ.revealed τ).map fun x (k : Fin (6 * 256)) =>
    ((0 : Vals) (1536 * τ + k)).2 + Common.image (g (.a key.rho)) (rounded (tb key) x 0) k
  d : ∀ A : ℕ → Vals, (∀ j, own j .key - own j .keyMask = curve 1 A (Tri.point j)) → ∀ j, (p j).maskedKey = fun k => (cut (2816, 0) (A 0) k).1
theorem batch_at (g : Oracles) (key : KeyInfo) (v : Sit → Vals) (home : key.committee = 0) {c : ℕ → Vals} (hc : ∀ j, v j = curve 1 c (Tri.point j))
    {T N κ₀} (he : BatchEarly key T (fun _ => 0) batchReplies N fun _ => κ₀) (late : ∀ i j, T i j .online = 0)
    (pad : ∀ j, κ₀.out j (own' (tb key) T (fun _ => 0) j) .pad = 0) :
    ∃ (S : Sc) (p : Sit → ReadyBatch), S.g = g ∧ S.t = tb key ∧ S.N = 2 ∧ S.sto = none ∧ S.key = key ∧ S.v = v ∧
    S.wd = 0 ∧ S.κ = (fun _ => κ₀) ∧ S.fin = (fun j => some (p j)) ∧ Full S (fun j => some <$> openMaskedKey (tb key) j key 0 κ₀.revealed) ∧
    (∀ j, S.own j = update (outOf S.t S.T 0 S.B S.κ j) .key (cut (2944, 1280) (v j))) ∧ Tied g key T κ₀ S.T S.B S.own p ∧
    (∀ i j, S.T i j .online = 0) ∧ ∀ j, S.own j .pad = 0 := by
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
    fun j => some (p j), batchReplies, [], 0, none⟩, p, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨d0 ▸ early, by rw [eq]; exact lt, k, Nat.succ_pos 1, by simp, fun j _ => (tb_keeps key) ▸ mem_univ j, fun j => .inl (hp j), fun j n u => ?_⟩, eo,
    ⟨fld, fun j => ?_, fun j n => ?_, fun j => ?_, fun A u j => load_d g key _ _ _ u j (hp j)⟩,
    fun i j => funext fun k => by simp only [plainOf, late, Pi.zero_apply, ite_self], fun j => ?_⟩
  · rw [if_neg (by simp)]; exact (walk_at hl.calm (w j) n u).2.resolve_right fun c => by have : n ≤ 2 := u; omega
  · exact (congrArg (fun b : Sit → Message Tri => (b j).toCoordinator) (show B 2 = _ from whole_early 2 (show 2 < 17 by decide))).trans (told_at rfl rfl ..)
  · have al := alike_own k (B := B) (whole_early 1 (show 1 < 17 by decide)) j
    rw [d0] at al
    simp only [Plan.additiveShare, Plan.weightedMask, Road.Sight.cx_eq (trio_ok 1) k.ok al, Road.Sight.round_eq (trio_ok 1) k.ok al]; rfl
  · have := (walk_at hl.calm (w j) 2 le_rfl).1
    rw [hp j] at this
    cases this with | done u => exact ⟨u _ rfl, (pool_shown g base he j (hp j)).1, word ▸ More.pool_image g base he j (hp j)⟩
  · have hN : N - 1 + 1 = N := by have := he.long; omega
    have z (s) : padOver j s (own' (tb key) T δ j).streams .online = 0 := by simp [padOver, own', Witness.ownOf, late, Witness.nth_zero']
    simp only [own, keepB, entryAt, hN, own_ge_two (tb key) T δ batchReplies rfl he.long j, passed_zero (P := []) (by simp), z]
    simp [κ, δ, pad j]
end MoulinHelped.ByteMove.Run.Sign.Keyed
