import Ml87.Fips204.ReadsOn.Proof.Until
-- A copy of `Fips204.ReadsOn.Proof.Standard` at the constants of ML-DSA-87.
noncomputable section
namespace ReadsOn
open Common Common.Hop Fips204.LongBall Classical Function
open Fips204 (Bits vstep h_length h_take sampleInBall_fold vstep_done sampleInBall_keeps bytesToBits Xof Bound ml87 stream expandA verifyInternal pkDecode sigDecode toPK toSig)

theorem taken (h : Bits) (l : List (Fin 256)) (s : Fips204.R × ℕ) (hs : s.2 ≤ 256) :
    ∃ l' : List (Fin 256), l'.length + s.2 ≤ 256 ∧ l'.foldl (vstep ml87 h) s = l.foldl (vstep ml87 h) s := by
  induction l generalizing s with
  | nil => exact ⟨[], by simpa, rfl⟩
  | cons j l ih =>
    by_cases c : s.2 < 256 ∧ j.val ≤ s.2
    · have e : (vstep ml87 h s j).2 = s.2 + 1 := by rw [vstep, if_pos c]
      obtain ⟨l', h1, h2⟩ := ih (vstep ml87 h s j) (by omega)
      exact ⟨j :: l', by rw [List.length_cons]; omega, h2⟩
    · obtain ⟨l', h1, h2⟩ := ih s hs
      exact ⟨l', h1, by rw [h2, List.foldl_cons, vstep, if_neg c]⟩
theorem packs {s m c} (hc : c ∈ ball s m) : ∃ o : Out, c ∈ ball (stream o) 256 := by
  let X : Xof := ⟨fun _ => s, fun _ => s⟩
  obtain ⟨l, h1, h2⟩ := taken (bytesToBits (X.h [] 8)) ((X.h [] m).drop 8) (.replicate _ 0, 256 - ml87.tau) (by norm_num)
  let L := X.h [] 8 ++ l
  let o : Out := fun i => L.getD i 0
  let Y : Xof := ⟨fun _ => stream o, fun _ => stream o⟩
  have hl : l.length ≤ 60 := by simp at h1; omega
  have pre : L <+: Y.h [] 256 := by
    have len : L.length ≤ 256 := by simp [L, h_length]; omega
    refine List.prefix_iff_eq_take.2 (List.ext_getElem (by simp [h_length, len]) fun i hi _ => ?_)
    rw [List.getElem_take]
    simp only [Xof.h, List.getElem_ofFn, Y, stream, dif_pos (hi.trans_le len), o]
    exact (List.getD_eq_getElem _ _ hi).symm
  obtain ⟨t, ht⟩ := pre
  have e8 : Y.h [] 8 = X.h [] 8 := by
    rw [← h_take (X := Y) [] (show 8 ≤ 256 by norm_num), ← ht, List.append_assoc, List.take_left' (h_length _ _)]
  have ed : (Y.h [] 256).drop 8 = l ++ t := by rw [← ht, List.append_assoc, List.drop_left' (h_length _ _)]
  refine ⟨o, ?_⟩
  simp only [ball, sampleInBall_fold, Option.mem_def] at hc ⊢
  split_ifs at hc with d
  rw [e8, ed, List.foldl_append, h2, vstep_done _ _ _ d, if_pos d, hc]
theorem ball_one {s m m' c c'} (h : c ∈ ball s m) (h' : c' ∈ ball s m') : c = c' := by
  have k := sampleInBall_keeps (p := ml87) (X := ⟨fun _ => s, fun _ => s⟩) []
  exact Option.some.inj ((k ⟨m, 0, 0, 0⟩ ⟨max m m', 0, 0, 0⟩ ⟨le_max_left .., le_rfl, le_rfl, le_rfl⟩ c h).symm.trans
    (k ⟨m', 0, 0, 0⟩ ⟨max m m', 0, 0, 0⟩ ⟨le_max_right .., le_rfl, le_rfl, le_rfl⟩ c' h'))
theorem out_stream (o : Out) (x) : Xof.out ⟨fun _ => stream o, fun _ => stream o⟩ x = o := funext fun i => by simp [Xof.out, stream]
theorem onward_ball {s m c} (hc : c ∈ ball s m) : c ∈ ball (stream (onward s)) 256 := by
  unfold onward
  split_ifs with h
  · obtain ⟨m', c', h1, h2⟩ := h.2.choose_spec
    rwa [ball_one hc h1]
  · have : cut s ∉ short := fun e => h ⟨e, (packs hc).imp fun o ho => ⟨m, c, hc, ho⟩⟩
    obtain ⟨c', h'⟩ := Option.ne_none_iff_exists'.1 this
    have e := Fips204.LongBall.ball_out ⟨fun _ => s, fun _ => s⟩ ⟨0, 0, 0, 0⟩ []
    have e2 : c' ∈ ball s 256 := e.trans h'
    rw [ball_one hc e2]; exact h'
theorem onward_spec : Onward := fun _ => ⟨fun h => dif_neg fun e => h e.1, fun _ c hc =>
  ⟨fun e => Option.some_ne_none c (Eq.trans (Option.mem_def.1 (onward_ball hc)).symm e),
    (congrArg Common.sampleInBall (out_stream _ [])).symm.trans (Fips204.ball_out (b := ⟨256, 0, 0, 0⟩) le_rfl (onward_ball hc))⟩⟩
theorem ball_eq (X : Xof) (b : Bound) (ct : Bytes) : Fips204.sampleInBall ml87 X b ct = ball (X.H ct) b.ball := rfl

/-- Hashes whose first 256 bytes are those of whole X. -/
def folded (X : Xof) : Xof := ⟨fun x => stream (whole X x), X.G⟩
theorem folded_out (X : Xof) : (folded X).out = whole X := funext fun x => funext fun i => by simp [Xof.out, folded, stream]
theorem folded_h (X : Xof) {x : Bytes} (hx : x.length ≠ 64) {n : ℕ} (hn : n ≤ 256) : (folded X).h x n = X.h x n :=
  congrArg List.ofFn (funext fun i => by simp [folded, whole, hx, stream, Xof.out, i.2.trans_le hn])
theorem folded_ball (X : Xof) (b : Bound) {ct : Bytes} (hx : ct.length = 64) {m c} (hc : c ∈ ball (X.H ct) m) :
    c ∈ Fips204.sampleInBall ml87 (folded X) { b with ball := 256 } ct := by
  rw [ball_eq]; simpa only [folded, whole, if_pos hx] using onward_ball hc

theorem w1_length (w : Vec 8 (ZMod 16)) : (Common.w1Encode w).length = 1024 := by rw [w1Encode_form]; exact List.length_ofFn
theorem ct_length {sig : Bytes} (hl : sig.length = 4627) : (sigDecode ml87 sig).1.length = 64 := by
  rw [sigDecode, Fips204.part, List.length_take, List.length_drop, hl]; rfl
theorem same (X : Xof) (b : Bound) {pk M sig : Bytes} (hp : pk.length = 2592) (hM : M ≠ []) {A} (hA : A ∈ expandA ml87 X b (pkDecode ml87 pk).1) {m c}
    (hc : c ∈ ball (X.H (sigDecode ml87 sig).1) m) (hl : sig.length = 4627) :
    verifyInternal ml87 X { b with ball := m } pk M sig = verifyInternal ml87 (folded X) { b with ball := 256 } pk M sig := by
  have hc' := folded_ball X b (ct_length hl) hc
  have hc2 : c ∈ Fips204.sampleInBall ml87 X { b with ball := m } (sigDecode ml87 sig).1 := hc
  have hA1 : expandA ml87 X { b with ball := m } (pkDecode ml87 pk).1 = some A := hA
  have hA2 : expandA ml87 (folded X) { b with ball := 256 } (pkDecode ml87 pk).1 = some A := hA
  unfold verifyInternal
  rw [folded_h X (x := pk) (by omega) (by norm_num), folded_h X (by rw [List.length_append, h_length]; have := List.length_pos_iff.2 hM; omega) (by norm_num)]
  unfold Fips204.verifyMu
  simp only [hA1, hA2, Option.mem_def.1 hc', Option.mem_def.1 hc2, Option.bind_eq_bind, Option.bind_some]
  split_ifs
  · rfl
  split
  · rw [folded_h X (by rw [List.length_append, h_length, Fips204.w1Encode_toVec, w1_length]; omega) (by decide)]
  · rfl

theorem standard : Standard := by
  intro X
  refine ⟨fun b pk M sig hp hM A hA => ?_, fun mu w1 hmu => ?_⟩
  · have key {m c} (hc : c ∈ ball (X.H (sigDecode ml87 sig).1) m) (hl : sig.length = 4627) := by
      have := Fips204.agrees (folded X) { b with ball := 256 } pk M sig A le_rfl hp hA
        (Option.isSome_iff_exists.2 ⟨c, folded_ball X b (ct_length hl) hc⟩)
      rw [← same X b hp hM hA hc hl, folded_out] at this
      exact this
    refine ⟨fun ⟨m, hv⟩ => ?_, fun ⟨m, hm⟩ h => ?_⟩
    · have : sig.length = 4627 ∧ (ball (X.H (sigDecode ml87 sig).1) m).isSome := by
        rw [← ball_eq X { b with ball := m }]
        by_contra hn
        have hA1 : expandA ml87 X { b with ball := m } (pkDecode ml87 pk).1 = some A := hA
        unfold verifyInternal Fips204.verifyMu at hv
        simp only [hA1] at hv
        split_ifs at hv with d
        · simp at hv
        · have hs := Option.not_isSome_iff_eq_none.1 fun e => hn ⟨not_not.1 fun e => d (.inr e), e⟩
          simp only [hs] at hv
          split at hv <;> simp at hv
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 this.2
      exact (key hc this.1).1 hv
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hm
      exact ⟨m, (key hc h.1).2 h⟩
  · intro ct b c hc
    have e : take 64 (whole X (mu ++ Common.w1Encode w1)) = ct := by
      rw [whole, if_neg (by rw [List.length_append, w1_length]; omega)]
      exact h_take (X := X) _ (show 64 ≤ 256 by norm_num)
    show PMF.pure (take 64 (whole X _), Common.sampleInBall (whole X (take 64 (whole X _)))) = _
    rw [e, whole, if_pos (h_length _ _), ((onward_spec _).2 b.ball c hc).2]

theorem instances : Instances := by
  refine ⟨fun I Q Z α σ R V bad re e => ⟨fun β p => .reading e p, fun β o first host last A => ?_⟩, fun I Q α R Γ S H o re e => ?_, fun later => ?_⟩
  · refine (Until.reading e first).bind fun a b h => h ▸ Until.bind (.serve (fun x s => ?_) _ _) fun a b h => h ▸ .reading e _
    split_ifs
    exacts [.refl _, .reading e _]
  · refine fun A x h => h ⟨_, Eq, _, fun x s => if o x then raise (Γ.host x s) else reading re (raise (Γ.host x s)), _, (Until.reading e _).pair, fun x s s' hx t => ?_, fun x s s' hx t => ?_,
      fun a s s' t => t ▸ (Until.reading e _).mono fun _ _ h => h ▸ id⟩
    · subst t; rw [if_pos hx]; exact (Until.refl _).pair
    · subst t; rw [if_neg hx]; exact (Until.reading e _).pair
  · intro re
    refine ⟨fun x o h => ?_, fun X hX β p => ?_⟩
    · have c : cut (join o (later x)) = o := funext fun i => by simp [cut, join]
      simp only [re]; split_ifs
      exacts [((onward_spec _).1 (by rwa [c])).trans c, rfl]
    · have e (x) : re x (X.out x) = whole X x := by
        have : join (X.out x) (later x) = X.H x := funext fun i => by
          unfold join; split_ifs with h
          exacts [rfl, (hX x i (by omega)).symm]
        simp only [re, whole, this]
      induction p with
      | ret a => rfl
      | draw p k ih => exact congrArg p.bind (funext ih)
      | ask x k ih => exact (ih (re x (X.out x))).trans (by rw [e]; rfl)
end ReadsOn
