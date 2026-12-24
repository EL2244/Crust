import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.StoresForms
/-! # The move beside a corrupt member: StoresTop -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.Beside
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (zeros keyTask handTask)
open MoulinHelped.Moved.ByteMove.Hand (Tri Sit tK tH Kind commonOf privateOf listOf handOf sumOf Plain)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Moved.ByteMove.Hand (Sc lvl lvl_out)
theorem level_none (S : Sc) (n j) : level S n ∅ j = if j ∈ goers S.t then min n (takesOf S.t j + 1) else 0 := by rw [level, lvl_out (notMem_empty j)]
theorem even_codes : Even kem ∧ site.Codes Tri := by
  refine ⟨fun x => (show (List.ofFn x ++ List.replicate 1504 0).length = _ by rw [List.length_append, List.length_ofFn, List.length_replicate]),
    fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_⟩
  have a' : Tri.committee i = a := (mem_filter.1 hi).2
  have b' : Tri.committee j = b := (mem_filter.1 hj).2
  have s : ∀ k, Tri.committee k < 256 := by decide
  have := congrArg Fin.val e
  have := s i; have := s j
  simp only [Fin.val_ofNat] at *; omega
theorem stores : Making.Beside := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂⟩ := plots formPart
  obtain ⟨f, tb⟩ := tablePart S.g S.T (t₁ ▸ ok.ok.plain)
  obtain ⟨l₁, same₁, h₁⟩ := whole ok (formPart _ ok.kind) 0 fun _ => .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)
  obtain ⟨l₂, same₂, h₂⟩ := whole ok' (formPart _ ok'.kind) 1 fun j => .open 1 (encode (partsOf (tH S.key))) 0 0 (if j ∈ Tri.members 0 then none else some S.key) (roster 0) (roster 1)
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have a₁ : goers S.t = Tri.members 0 := by rw [goers, show seats S.t = Tri.members 0 from t₁ ▸ MoulinHelped.Moved.ByteMove.Hand.Script.Kind.act rfl]; decide
  have a₂ : goers S'.t = univ.erase bad := by rw [goers, show seats S'.t = univ from t₂ ▸ all_seats _]
  have ev : (seen start).events = [.corrupt bad] := by simp [seen, RealKem.plain, asRead, start, corrupt_eq]
  have ag (j r) : ages (seen start) j r = [] := by simp [ages, ev]
  have ne : one ≠ 0 := fun e => by have := congrFun e 0; revert this; decide
  have other (j : Sit) : j ∉ Tri.members 0 ↔ j ∈ Tri.members 1 := by revert j; decide
  have kb : keyAt (roster 1) bad = listedKey bad := key_roster bad
  refine ⟨Tri, site, kem, S.g, f, l₁ ++ l₂, S.key, 1, 1, one, roster 1, bad, MoulinHelped.Moved.Witness.trio_ok 2,
    fun _ _ => by rw [enc_even]; exact (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    by rw [← MoulinHelped.ByteMove.Wit.plain_fail]; unfold MoulinHelped.Kem.fail; simp only [enc_even]; rfl, even_codes.1, even_codes.2, by rw [home]; decide, by rw [home]; decide, by decide, by decide, corrupt_eq,
    fun u e => by have := listed_bad; rw [← kb, e, even] at this; exact absurd this (by decide), fun m => ?_, fun x v p t n s k old new e => ?_, fun m => ?_⟩
  · show (if bad ∈ Tri.corrupt then RealKem.encaps kem (keyAt (roster 1) bad) (head (pad m)) else _) = _
    rw [if_pos (by rw [corrupt_eq]; exact mem_singleton_self _), show head (pad m) = m from funext fun n => dif_pos n.2, kb, RealKem.encaps, enc_odd listed_bad, asCt_zero]
  · rcases List.mem_append.1 v with v | v
    · obtain w | ⟨_, w⟩ := same₁ x v <;> cases e.symm.trans w; rfl
    · obtain w | ⟨_, w⟩ := same₂ x v <;> cases e.symm.trans w; rfl
  obtain ⟨a, q, mem, st⟩ := tb m
  refine ⟨_, mem _, ?_⟩
  let M (t : Task Tri) (r : Dig) := t = tK ∧ r = 0 ∨ t = tH S.key ∧ r = one
  have z₁ := h₁ _ a S.T start M st q (fun j u i h out => by rw [t₁]; exact (q j).make (a₁ ▸ u) ..) (.inl (by rw [t₁]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₁]; nofun, fun j u d _ => by
      rw [t₁]
      refine ⟨_, ⟨fun _ => none, ∅⟩, .make (a₁ ▸ u), ?_, rfl⟩
      rw [Desk.holds, (formPart tK (.inl rfl)).shape]; exact if_pos rfl⟩
    ⟨⟨fun i g h => g (by simpa [Log.Corrupt, start, corrupt_eq] using h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl⟩, fun j u => by
      rw [level_none, if_pos u, Nat.zero_min]; exact ⟨rfl, fun _ _ => rfl, nofun, ⟨fun _ => none, ∅⟩, rfl⟩, fun _ _ => rfl, fun _ => id,
      fun l _ _ _ _ _ _ e => (by rw [ev] at e; rcases l with _ | ⟨_, _ | _⟩ <;> cases e), fun _ _ _ _ _ h => (by simp [ev] at h),
      fun j => ⟨fun r => by rw [ag]; exact List.nodup_nil, fun _ h => (by rw [ag] at h; cases h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [level_none] at h; split_ifs at h <;> omega)⟩
  generalize hc : after (tableAt S.g f m) l₁ start = c at z₁
  have lv (j) (u : j ∈ Tri.members 0) : level S 32 ∅ j = 32 := by rw [level_none, a₁, if_pos u, t₁]; rfl
  have held (j) (u : j ∈ Tri.members 0) : ∃ κ, (c.state j).1.1.2.named = [(zeros 64, S.key, S.v j, κ)] := by
    obtain ⟨κ, w⟩ := (z₁.desk j (a₁ ▸ u)).named
    rw [lv j u, if_pos (by rw [t₁, s₁]; decide)] at w
    exact ⟨κ, w⟩
  have key₁ : Named (seen c).events S.key := z₁.stored ⟨j₀, by rw [lv _ (by decide), t₁, s₁]; decide⟩
  have z₂ := h₂ _ a S.T c M st (g₂ ▸ q) (fun j _ i h out => by rw [t₂, T₂]; exact ((q j).move ..).trans (by split_ifs <;> rfl)) (.inr (by rw [t₂]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₂]; rintro _ ⟨⟩; exact key₁, fun j _ d e => by
      rw [t₂, Desk.holds, (formPart _ (t₂ ▸ ok'.kind)).shape]
      by_cases u : j ∈ Tri.members 0
      · obtain ⟨κ, w⟩ := held j u
        have w : d.named.lookup (zeros 64) = some (S.key, S.v j, κ) := by rw [e, w]; exact List.lookup_cons_self
        beta_reduce
        rw [if_pos u, if_pos u]
        refine ⟨_, ⟨κ, Tri.members 1⟩, .hand _ _ u home w, (if_pos rfl).trans ((if_pos u).trans ?_), rfl⟩
        show (d.named.lookup (zeros 64)).bind _ = _
        rw [w]; exact if_pos rfl
      · beta_reduce
        rw [if_neg u, if_neg u]
        exact ⟨_, ⟨fun _ => none, Tri.members 1⟩, .join _ ((other j).1 u) home, (if_pos rfl).trans (if_neg u), rfl⟩⟩
    ⟨z₁.clear, fun j u => by
      rw [level_none, if_pos u, Nat.zero_min]
      refine ⟨?_, fun r w => ?_, nofun, ⟨fun _ => none, ∅⟩, (List.append_nil _).symm⟩ <;> by_cases x : j ∈ goers S.t
      exacts [(z₁.desk j x).armed, by rw [z₁.rest j x]; rfl, (z₁.desk j x).free r (.inl (by omega)), by rw [z₁.rest j x]; rfl], fun _ _ => rfl, fun _ => id, z₁.trusted, z₁.marks,
      fun j => ⟨(z₁.line j).1, fun k h => (by rw [t₂, (z₁.line j).2.2 _ (by rw [t₁]; exact ne), ag] at h; cases h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [level_none] at h; split_ifs at h <;> omega)⟩
  show (let c := RealKem.plain (asRead (after (tableAt S.g f m) (l₁ ++ l₂) start)); _)
  rw [show (eval (tableAt S.g f m) ((sending kem (l₁ ++ l₂)).serve rule.answer start)).2 = after (tableAt S.g f m) l₂ c from hc ▸ after_append ..]
  generalize after (tableAt S.g f m) l₂ c = c' at z₂ ⊢
  have lv' (j) (u : j ∈ (Tri.members 1).erase bad) : level S' 32 ∅ j = 9 := by
    rw [level_none, a₂, if_pos (mem_erase.2 ⟨ne_of_mem_erase u, mem_univ _⟩), t₂, show takesOf (tH S.key) j = 8 from if_neg ((other j).2 (mem_of_mem_erase u))]; rfl
  have ran {t rid} (v : Ran (seen c') t rid) : M t rid := let ⟨_, _, _, _, _, _, m, e⟩ := v; (z₂.marks _ _ _ _ _ m).2 _ e
  have stored {w : Log (layered W)} {key} : Named w.events key → Stored w key := fun ⟨i, r, x, y, n, u, v, _⟩ => ⟨i, r, x, y, n, u, v⟩
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  refine ⟨fun t rid v => ⟨j₀, ?_, fun u => ?_, (z₂.line _).1 _⟩, ⟨⟨one' _ 0 fun y ⟨_, v⟩ => ?_, one' _ one fun y ⟨_, _, _, v⟩ => ?_⟩, fun _ _ _ _ _ _ v => (nomatch (z₂.marks _ _ _ _ _ v).1), z₂.trusted⟩,
    stored (let ⟨i, r, x, y, n, u, v⟩ := key₁; ⟨i, r, x, y, n, z₂.kept u, v⟩), stored (k₂ ▸ z₂.stored ⟨j₁, by rw [lv' _ (by decide), t₂, s₂]; show 3 + 5 < 9; decide⟩), ?_,
    fun ⟨i, _, x, u, y, v, _, w⟩ => w ((z₂.clear.made i x u).trans (z₂.clear.made i y v).symm), fun ⟨i, _, x, u, y, v, q, w⟩ => w ((z₂.clear.tops i x u).trans (q ▸ (z₂.clear.tops i y v).symm)),
    fun i u => ?_, fun i u => ?_, by decide +kernel, fun i u k hk => ?_⟩
  · rcases ran v with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact mem_union_left _ (show j₀ ∈ Tri.members 0 by decide)
  · obtain ⟨e, u, w⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact z₂.clear.clean _ (by decide) u'
  · exact (ran v).elim (·.2) (nomatch ·.1)
  · exact (ran v).elim (nomatch ·.1) (·.2)
  · have := z₂.ran ⟨j₁, by rw [lv' _ (by decide)]; decide⟩
    rw [t₂] at this; rw [home]; exact this
  · obtain ⟨κ, w⟩ := held i (home ▸ u)
    obtain ⟨_, w'⟩ := (z₂.desk i (a₂ ▸ mem_erase.2 ⟨fun e => absurd (e ▸ home ▸ u) (by decide), mem_univ i⟩)).named
    exact ⟨_, List.mem_map.2 ⟨(zeros 64, S.key, S.v i, κ), by show _ ∈ (c'.state i).1.1.2.named; rw [w', w]; exact .head _, rfl⟩, rfl⟩
  · obtain ⟨κ, w⟩ := (z₂.desk i (a₂ ▸ mem_erase.2 ⟨ne_of_mem_erase u, mem_univ i⟩)).named
    rw [lv' i u, if_pos (by rw [t₂, s₂]; show 3 + 5 < 9; decide)] at w
    exact ⟨_, List.mem_map.2 ⟨(zeros 64, S'.key, S'.v i, κ), by show _ ∈ (c'.state i).1.1.2.named; rw [w]; simp, rfl⟩, k₂⟩
  · have g : i ∈ goers S'.t := a₂ ▸ mem_erase.2 ⟨u, mem_univ i⟩
    have := z₂.took i k (by rw [level_none, if_pos g, t₂]; unfold takesOf; dsimp only; split_ifs <;> omega)
    rw [t₂] at this; rw [home]; exact this
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.Beside
