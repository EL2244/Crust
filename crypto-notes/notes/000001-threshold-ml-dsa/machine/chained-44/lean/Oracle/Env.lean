import Oracle.EnvA
import Calls.Types
/-! The streams of ExpandA and SampleInBall give Env. -/
namespace Threshold.Orc
open Skel Skel.Prog Skel.Dist Classical
open E2E (Y Env Rho Mat envLaw bytesOf rhoBytes tab)
open MM (univ)
open Vecs (T48)
variable {X α : Type} (e : XQ → X) (E : Env) (pad : Pad)

theorem known_xa (ρ : Rho) {n i : Nat} (hn : n < 16) (hi : i < 16) : known E pad (.shake128, rhoBytes ρ ++ [n % 4, n / 4], i) =
    some (chunk (plant ((pad ρ).getD n []) (hats (E.xa ρ) n)) i) := by
  have l := rhoBytes_len ρ
  have a : (rhoBytes ρ ++ [n % 4, n / 4]).take 32 = rhoBytes ρ := List.take_left' l
  have b : (rhoBytes ρ ++ [n % 4, n / 4]).getD 32 0 + 4 * (rhoBytes ρ ++ [n % 4, n / 4]).getD 33 0 = n := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (l ▸ Nat.le_refl 32),
      List.getElem?_append_right (l ▸ (by decide : 32 ≤ 33)), l]
    show n % 4 + 4 * (n / 4) = n
    omega
  simp only [known, a, b, rho_decode, hn, hi, and_self, if_true]
theorem known_sb (c : Fin 32 → Fin 256) {i : Nat} (hi : i < 4) : known E pad (.shake256, bytesOf c, i) = some (chunk (bytesOf (E.sb c)) i) := by
  simp only [known, bytes_decode, hi, and_self, if_true]
theorem answer_cshake (x : Bytes) (i : Nat) : answer e E pad (.cshake, x, i) = .inr (e (.cshake, x, i)) := rfl
theorem answer_h {x : Bytes} (h : x.length ≠ 32) (i : Nat) : answer e E pad (.shake256, x, i) = .inr (e (.shake256, x, i)) := by
  have : known E pad (.shake256, x, i) = none := if_neg fun c => h (by rw [c.1]; exact E2E.PF.bytesOf_length _)
  rw [answer, this]; rfl
theorem answer_inr {p : XQ} {z : X} (h : answer e E pad p = .inr z) : z = e p := by
  unfold answer at h
  cases k : known E pad p with
  | none => rw [k] at h; exact (Sum.inr.inj h).symm
  | some y => rw [k] at h; cases h
theorem answer_inl {p : XQ} {y : Y} (h : known E pad p = some y) : answer e E pad p = .inl y := by rw [answer, h]; rfl

theorem mapM_ret {Q A β γ : Type} {f : β → Prog Q A γ} {g : β → γ} (l : List β) (h : ∀ b ∈ l, f b = .ret (g b)) :
    l.mapM f = .ret (l.map g) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [mapM_cons', h b (by simp), ih fun c hc => h c (by simp [hc])]; rfl
/-- A hash whose chunks are all known is a part of the string from which they are cut. -/
theorem tr_hash {d : Dom} {x s : Bytes} {n k : Nat} (hk : (n + 63) / 64 = k) (hl : s.length = 64 * k) (hs : ∀ b ∈ s, b < 256)
    (h : ∀ i, i < k → known E pad (d, x, i) = some (chunk s i)) : tr (answer e E pad) (hash d x n) = .ret (s.take n) := by
  have a := tr_askAll_inl (f := answer e E pad) (F := fun p => chunk s p.2.2) (pts d x k) fun p hp => by
    obtain ⟨d', x', i⟩ := p
    obtain ⟨rfl, rfl, hi⟩ := mem_pts.1 hp
    exact answer_inl e E pad (h i hi)
  rw [hash_eq, hk, tr, LazyTools.subst_map]
  rw [tr] at a
  rw [a]
  show Prog.ret (join n _) = _
  rw [pts, List.map_map, join]
  exact congrArg (fun b => Prog.ret (List.take n b)) (join_chunks hl hs)

theorem tr_expandA {pad : Pad} (hp : goodPads.Supp pad) (ρ : Rho) :
    tr (answer e E pad) (Fips.expandA (rhoBytes ρ)) = .ret (tab 16 (hats (E.xa ρ))) := by
  obtain ⟨h1, h2⟩ := goodPads_supp hp
  rw [Fips.expandA_eq, tr, LazyTools.subst_mapM]
  refine mapM_ret _ fun n hn => ?_
  have hn := List.mem_range.1 hn
  obtain ⟨l, b⟩ := padLaw_supp h1 ρ hn
  have a := tr_hash e E pad (n := 1008) (k := 16) rfl ((length_plant _ _).trans l) (plant_lt b (hats_lt (E.xa ρ) n))
    fun i hi => known_xa E pad ρ hn hi
  have c := coeffs_plant (fun x m => b x (List.mem_of_mem_take m)) (hats_lt (E.xa ρ) n) (Nat.le_trans (Nat.le_of_eq (length_hats _ _)) (h2 ρ n hn))
  rw [length_hats, ← plant_take _ _ 336] at c
  rw [tr] at a
  rw [Fips.rejNTTPoly_eq, bind_eq, LazyTools.subst_bind, a]
  exact congrArg Prog.ret c
theorem tr_matA {E : Env} {pad : Pad} (hE : envLaw.Supp E) (hp : goodPads.Supp pad) (ρ : Rho) :
    tr (answer e E pad) (Fips.matA (rhoBytes ρ)) = .ret (E.xa ρ) := by
  have a := tr_expandA e E hp ρ
  rw [tr] at a
  rw [Fips.matA, tr, LazyTools.subst_map, a]
  exact congrArg Prog.ret (matrix_hats (envLaw_supp hE ρ))
theorem tr_sampleInBall (c : Fin 32 → Fin 256) : tr (answer e E pad) (Fips.sampleInBall (bytesOf c)) = .ret (Sig.sibLoop
    (fun t => ((bytesOf (E.sb c)).getD (t / 8) 0).testBit (t % 8)) ((bytesOf (E.sb c)).drop 8) 217 fun _ => 0) := by
  have a := tr_hash e E pad (n := 256) (k := 4) rfl (E2E.PF.bytesOf_length (E.sb c)) (bytesOf_small _)
    fun i hi => known_sb E pad c hi
  rw [tr, List.take_of_length_le (Nat.le_of_eq (E2E.PF.bytesOf_length _))] at a
  rw [Fips.sampleInBall_eq, bind_eq, tr, LazyTools.subst_bind, a]
  rfl
theorem tr_challenge_cut (c : Fin 32 → Fin 256) : tr (answer e E pad) (Fips.challenge (bytesOf c)) = .ret (E.sib (bytesOf c)) := by
  have a := tr_sampleInBall e E pad c
  rw [tr] at a
  rw [Fips.challenge, tr, LazyTools.subst_map, a, Env.sib, bytes_decode]
  rfl
theorem take_bytes {n m : Nat} (h : m ≤ n) (y : Fin n → Fin 256) : (bytesOf y).take m = bytesOf fun i : Fin m => y ⟨i.val, by omega⟩ := by
  apply List.ext_getElem
  · rw [List.length_take, E2E.PF.bytesOf_length, E2E.PF.bytesOf_length]; omega
  · intro i h1 h2
    unfold bytesOf at *
    rw [List.getElem_take, List.getElem_map, List.getElem_map, List.getElem_finRange, List.getElem_finRange]; rfl
/-- SampleInBall reads the first 32 bytes. -/
theorem sib_take (x : Bytes) : E.sib (x.take 32) = E.sib x := by
  have : (fun i : Fin 32 => Fin.ofNat 256 ((x.take 32).getD i 0)) = fun i : Fin 32 => Fin.ofNat 256 (x.getD i 0) := funext fun i => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]
  rw [Env.sib, Env.sib, this]
theorem tr_challenge (c : T48) : tr (answer e E pad) (Fips.challenge ((bytesOf c).take 32)) = .ret (E.sib (bytesOf c)) := by
  rw [← sib_take E (bytesOf c), take_bytes (by decide) c]
  exact tr_challenge_cut e E pad _

/-- The points that ExpandA reads on ρ, and those that SampleInBall reads on c. -/
def ptsA (ρ : Rho) : List XQ := (List.range 16).flatMap fun n => pts .shake128 (rhoBytes ρ ++ [n % 4, n / 4]) 16
def ptsB (c : Fin 32 → Fin 256) : List XQ := pts .shake256 (bytesOf c) 4
theorem length_ptsA (ρ : Rho) : (ptsA ρ).length = 256 := by
  simp only [ptsA, List.length_flatMap, length_pts]; decide
theorem length_ptsB (c : Fin 32 → Fin 256) : (ptsB c).length = 4 := length_pts ..
theorem mem_ptsA {ρ : Rho} {p : XQ} :
    p ∈ ptsA ρ ↔ ∃ n, n < 16 ∧ p.1 = .shake128 ∧ p.2.1 = rhoBytes ρ ++ [n % 4, n / 4] ∧ p.2.2 < 16 := by
  simp only [ptsA, List.mem_flatMap, List.mem_range, mem_pts]
theorem nodup_ptsA : ((univ Rho).flatMap ptsA).Nodup := by
  refine nodup_groups MM.nodup_univ (fun ρ => nodup_groups List.nodup_range (fun _ => nodup_pts ..) fun n n' p h h' => ?_)
    fun ρ ρ' p h h' => ?_
  · have := List.append_cancel_left ((mem_pts.1 h).2.1.symm.trans (mem_pts.1 h').2.1)
    simp only [List.cons.injEq, and_true] at this
    omega
  · obtain ⟨n, _, _, a, _⟩ := mem_ptsA.1 h
    obtain ⟨n', _, _, a', _⟩ := mem_ptsA.1 h'
    exact rhoBytes_inj (List.append_inj_left (a.symm.trans a') (by rw [rhoBytes_len, rhoBytes_len]))
theorem nodup_ptsB : ((univ (Fin 32 → Fin 256)).flatMap ptsB).Nodup :=
  nodup_groups MM.nodup_univ (fun _ => nodup_pts ..) fun _ _ _ h h' =>
    E2E.PF.bytesOf_inj ((mem_pts.1 h).2.1.symm.trans (mem_pts.1 h').2.1)

theorem streamA_eq (ρ : Rho) : streamA (E.xa ρ) (pad ρ) = (ptsA ρ).map fun p => (known E pad p).getD fun _ => 0 := by
  rw [streamA, ptsA, List.map_flatMap]
  refine Sig.Encode.flatMap_congr' fun n hn => ?_
  rw [chunks, pts, List.map_map]
  exact List.map_congr_left fun i hi => by
    simp only [Function.comp, known_xa E pad ρ (List.mem_range.1 hn) (List.mem_range.1 hi), Option.getD_some]
theorem streamB_eq (c : Fin 32 → Fin 256) : chunks (bytesOf (E.sb c)) 4 = (ptsB c).map fun p => (known E pad p).getD fun _ => 0 := by
  rw [chunks, ptsB, pts, List.map_map]
  exact List.map_congr_left fun i hi => by
    simp only [Function.comp, known_sb E pad c (List.mem_range.1 hi), Option.getD_some]
theorem known_iff (p : XQ) : (known E pad p).isSome ↔ p ∈ (univ Rho).flatMap ptsA ∨ p ∈ (univ (Fin 32 → Fin 256)).flatMap ptsB := by
  obtain ⟨d, x, i⟩ := p
  simp only [List.mem_flatMap, MM.mem_univ, true_and, mem_ptsA, ptsB, mem_pts]
  constructor
  · intro h
    cases d with
    | shake128 =>
      refine Classical.byContradiction fun c => ?_
      rw [show known E pad (.shake128, x, i) = none from if_neg fun a => c (.inl ⟨_, _, a.2.1, rfl, a.1, a.2.2⟩)] at h
      cases h
    | shake256 =>
      refine Classical.byContradiction fun c => ?_
      rw [show known E pad (.shake256, x, i) = none from if_neg fun a => c (.inr ⟨_, rfl, a.1, a.2⟩)] at h
      cases h
    | cshake => cases h
  · rintro (⟨ρ, n, hn, rfl, rfl, hi⟩ | ⟨c, rfl, rfl, hi⟩)
    · rw [known_xa E pad ρ hn hi]; rfl
    · rw [known_sb E pad c hi]; rfl
theorem look_known (p : XQ) : look ((univ Rho).flatMap (fun ρ => (ptsA ρ).zip (streamA (E.xa ρ) (pad ρ))) ++
    ((univ (Fin 32 → Fin 256)).flatMap (fun c => (ptsB c).zip (chunks (bytesOf (E.sb c)) 4)) ++ [])) p = known E pad p := by
  have h := known_iff E pad p
  simp only [streamA_eq, streamB_eq E pad, groups_graph, look_graph]
  cases k : known E pad p with
  | none =>
    rw [k] at h
    rw [if_neg fun a => Bool.false_ne_true (h.2 (.inl a)), if_neg fun a => Bool.false_ne_true (h.2 (.inr a))]; rfl
  | some y =>
    rw [k] at h
    rcases h.1 rfl with a | a
    · rw [if_pos a]; rfl
    · rw [if_pos a, ite_self]; rfl

variable [DecidableEq X]
/-- **The lazy oracle on streams is Env, a pad, and a lazy oracle on the other points.** -/
theorem env_eq (he : ∀ p p', e p = e p' → p = p') (T : Orc α) (g : α → Rat) :
    (T.run (lazy (univ Y)) []).E (fun r => g r.1) =
      envLaw.E fun E => padLaw.E fun pad => ((tr (answer e E pad) T).run (lazy (univ Y)) []).E fun r => g r.1 := by
  have hY : univ Y ≠ [] := E2E.PF.univ_ne
  have a := fill_groups hY ptsB (univ (Fin 32 → Fin 256)) MM.nodup_univ nodup_ptsB T [] (fun _ _ => rfl) g
  have b := fun F : (Fin 32 → Fin 256) → List Y => fill_groups hY ptsA (univ Rho) MM.nodup_univ nodup_ptsA T
    ((univ (Fin 32 → Fin 256)).flatMap (fun c => (ptsB c).zip (F c)) ++ []) (fun p hp => look_groups_none F fun c hc => by
      obtain ⟨ρ, _, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨n, _, h1, _⟩ := mem_ptsA.1 hp
      have := (mem_pts.1 hc).1
      rw [h1] at this; cases this) g
  simp only [length_ptsA, length_ptsB] at a b
  rw [a, law_sb, envLaw, E_bind]
  simp only [b, law_xa, E_map]
  rw [E_comm]
  refine E_congr _ fun xa => E_congr _ fun sb => E_congr _ fun pad => ?_
  refine run_tr _ (fun p p' z h h' => he _ _ ((answer_inr e _ _ h).symm.trans (answer_inr e _ _ h'))) T _ [] (fun p => ?_) g
  refine (look_known ⟨xa, sb⟩ pad p).trans ?_
  unfold answer
  cases known ⟨xa, sb⟩ pad p <;> rfl
theorem env_le (he : ∀ p p', e p = e p' → p = p') (T : Orc α) (g : α → Rat) (hg : Test g) :
    (T.run (lazy (univ Y)) []).E (fun r => g r.1) ≤
      envLaw.E (fun E => goodPads.E fun pad => ((tr (answer e E pad) T).run (lazy (univ Y)) []).E fun r => g r.1) + 1 / 2 ^ 279 := by
  have key : ∀ f : Pad → Rat, Test f → padLaw.E f ≤ goodPads.E f + 1 / 2 ^ 279 := fun f hf => by
    have a := domBad_of_restrict (F := 1) (P := padLaw) (Q := goodPads) (fun pad => decide (¬ pad.Good))
      (Dom.of_eqv fun G => by simp only [goodPads, E_restrict, decide_not, Bool.not_not]) f hf
    have b := pad_bad
    rw [Rat.one_mul] at a
    exact Rat.le_trans a (Rat.add_le_add_left.2 b)
  rw [env_eq e he T g]
  refine Rat.le_trans (E_mono _ fun E => key _ fun pad => ⟨E_test_nonneg _ fun r => hg r.1, E_test_le_one _ fun r => hg r.1⟩) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ (by decide +kernel) fun _ _ => Rat.le_refl)
end Threshold.Orc
