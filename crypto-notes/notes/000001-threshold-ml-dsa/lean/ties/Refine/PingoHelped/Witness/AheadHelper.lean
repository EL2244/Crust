import Refine.PingoHelped.Witness.AheadChain
import Refine.PingoHelped.Proof.Ahead.Brief
/-! # Helpers ahead: the premises on a holder can be met, and a helper replies up to its deposits -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Ahead (Holder Form Brief getAll sure')
open List (range)
variable {Γ : Family}

/-- The same key with a head that names these forms. -/
def formed' (key : glaze_helped.key.Key) (forms : U8) : glaze_helped.key.Key :=
  { key with group := ⟨{ key.group.val with plan := { key.group.val.plan with forms } }⟩ }
theorem formed_key {key} {K : Signer Γ} (h : IsKey key K) (hn : K.named = true) (forms : U8) (h0 : forms.val ≠ 0) :
    IsKey (formed' key forms) { K with online := false } :=
  ⟨⟨h.group.row, ⟨⟨fun _ => .inl h0, fun _ => hn⟩, ⟨nofun, fun k => absurd k h0⟩, h.group.plan.2.2⟩, h.group.engine, h.group.names⟩,
    h.set, h.seeds, h.pairs, h.turns⟩
theorem exists_field {p} {K : Pingo.Signer Γ} {turns} (h : IsParts p K turns) : ∃ (τ : Tower) (π : Places Γ.row.T τ.E), ∀ j, π.x j = τ.byte (j + 1) := by
  obtain ⟨τ⟩ := Eng.tower
  obtain ⟨R, -⟩ := Eng.rigs Γ p { K with blocks := 1, size := 1 } turns τ ⟨h.row, h.set, h.place, h.seeds, h.pairs⟩ (by norm_num)
  exact ⟨R.τ, R.π, R.counts⟩
theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} : ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (by simp), mapM_some l fun b hb => h b (by simp [hb])]; rfl
theorem getAll_put (v : List F) : getAll v.length (v.flatMap putF) = .ok v := by
  have l : ∀ a ∈ v.map putF, a.length = 32 := fun a h => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; exact putF_length x
  have e : (range v.length).mapM (fun x => getF (((v.flatMap putF).drop (32 * x)).take 32)) = some ((range v.length).map (v[·]!)) := by
    refine mapM_some _ fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [List.flatMap_def, Pl.chunk 32 _ l i (by simpa using hi), List.getElem_map, getElem!_pos v i hi, getF, putF, number_le,
      Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by norm_num [prime])), if_pos (ZMod.val_lt _), ZMod.natCast_zmod_val]
  rw [getAll, if_pos (by simp [List.length_flatMap, putF_length, mul_comm]), e]
  exact congrArg Except.ok (List.ext_getElem (by simp) fun i h _ => by simp at h ⊢; simp [h])
theorem eats_sure {β : Type} {x : Except Abort β} {v} (h : x = .ok v) : Eats (sure' x) [] v := fun s => by subst h; rfl
theorem ends_pooling {f : Ahead.Stage → P (Bytes × Ahead.Stage)} {s m y} (h : Ends (f s) m y) : Holder.pooling f m s = some (.ok y.1, y.2) := by
  obtain ⟨t, e⟩ := h
  rw [Holder.pooling, e]; rfl

/-- Short requests on which Name, Start, the joint rounds, Roots, Toss and Echo reply in turn, and the last reply ends the pool. -/
def HelpsOn (H : Holder Γ) (O : Outside) (forms : ℕ) (fresh seed : Bytes) : Prop :=
  ∃ (r₀ r₁ r₂ r₃ r₄ y₀ y₁ y₂ y₃ y₄ t : Bytes) (s₀ s₁ s s₂ s₃ : Ahead.Stage), (∀ r ∈ [r₀, r₁, r₂, r₃, r₄], r.length < 2 ^ 32) ∧
    (Holder.opens H.K forms (1, 1, 1) fresh r₀).run = some (.ok ((y₀, H.Z, s₀), t)) ∧ Holder.pooling (H.start O) r₁ s₀ = some (.ok y₁, s₁) ∧
    Relation.ReflTransGen (fun a b => ∃ r y : Bytes, r.length < 2 ^ 32 ∧ Holder.pooling (H.engines O) r a = some (.ok y, b)) s₁ s ∧
    Holder.pooling (H.roots O seed) r₂ s = some (.ok y₂, s₂) ∧ Holder.pooling H.toss r₃ s₂ = some (.ok y₃, s₃) ∧
    Holder.pooling H.echo r₄ s₃ = some (.ok y₄, .ended) ∧ y₄ ≠ []

/-- The premises on the key and on the calls outside hold together, on a key whose head names the plain form, and the steps reply on one
line of requests at a helper. -/
theorem aheadHelper (hw : Words64) : ∃ (_ : glaze_helped.Ext) (Γ : Family) (key : glaze_helped.key.Key) (H : Holder Γ) (O : Outside) (live : _),
    IsKey key H.K ∧ Meets key O live ∧ Brief O live ∧ ¬ Ahead.Signs H.rig ∧
    ∀ seed, HelpsOn H O key.group.val.plan.forms.val (.replicate 64 0) seed := by
  let _ := calls
  obtain ⟨key₀', σ, h₀, s, -, -, -, -, -, idle⟩ := exists_key (Γ := triangle) hw triangle_row (fun _ => rfl) (.refl (Fin 5)) (4 : Fin 5) false 0
    (by norm_num) .Triangle nofun sides public₁ (.new _)
  have h := formed_key h₀ rfl 1#u8 (by decide)
  obtain ⟨O₀, live₀, m₀⟩ := meets_idle hw h s idle
  obtain ⟨start, step, live, m, brief⟩ := Ahead.briefly hw _ _ _ _ _ h m₀
  generalize ({ O₀ with start, step } : Outside) = O at m brief
  obtain ⟨e₀, out, e, r, dg, a1, a2, a3, a4⟩ := paces hw h.parts m.toMeetsRest.toMeetsEngine
  obtain ⟨τ, π, hπ⟩ := exists_field h.parts
  generalize hK : ({ signer (Γ := triangle) (.refl (Fin 5)) (4 : Fin 5) σ false 0 with online := false } : Signer triangle) = K at h
  have k0 : K.signers = [0, 1, 2, 3, 4] := by
    subst hK; exact List.filter_eq_self.2 fun i hi => decide_eq_true ⟨⟨i, List.mem_range.1 hi⟩, rfl⟩
  obtain ⟨k1, k2, k3⟩ : K.kid = .replicate 64 0 ∧ K.active = [0, 1, 2] ∧ K.j.val = 4 := by subst hK; exact ⟨rfl, rfl, rfl⟩
  let H : Holder triangle := ⟨K, τ, π, hπ, ⟨false, 1, 1, 1⟩⟩
  have off : ¬ Ahead.Signs H.rig := by show ¬ K.j.val < 3; omega
  have n30 : H.Z.coinRounds triangle = 30 := by rw [Form.coinRounds, show H.Z.count = 1 from rfl, levels_three]
  have r30 : H.Z.rounds triangle = 30 := n30
  have none' (n : ℕ) : (H.Z.ofPowers triangle n).2 = 0 := rfl
  refine ⟨calls, triangle, _, H, O, live, h, m, brief, off, fun seed => ?_⟩
  let r₀ := Ahead.request [0, 1, 2, 3, 4] [0, 1, 2] H.Z
  let x₀ := read (stream cshake "pingo/fresh" [.replicate 64 0]) 0 32
  obtain ⟨t, e₀'⟩ : Ends (Holder.opens K 1 (1, 1, 1) (.replicate 64 0)) r₀ (x₀, H.Z, .named r₀ x₀) := by
    refine .get ?_
    have one : Eats (number <$> take 1) [1] 1 := by
      have := (Eats.take (n := 1) (m := [1]) rfl).last (f := number)
      rwa [bind_pure_comp] at this
    show Ends _ (([0, 1, 2, 3, 4, 0, 1, 2].flatMap two) ++ ([1] ++ (two 1 ++ (two 1 ++ two 1)))) _
    refine (Eats.take (by decide)).then (one.then ((Eats.num (by norm_num)).then ((Eats.num (by norm_num)).then
      ((Eats.num (by norm_num)).done ((Eats.need ?_).then0 (.pure ..))))))
    exact ⟨by rw [k0, k2]; rfl, by decide, by simp [Form.Fine], le_rfl, le_rfl, le_rfl⟩
  let r₁ : Bytes := .replicate 128 0 ++ x₀
  have lx : x₀.length = 32 := read_length ..
  have l₁ : r₁.length = 32 * 5 := by simp [r₁, lx]
  have first (l) (h : label l ≠ []) (p k) (hk : 0 + k ≤ 136) : read (stream cshake l p) 0 k = le k (block l p) := by
    rw [read_block l h p 0 k hk, pow_zero, Nat.div_one]
  have p : poolName K.kid r₀ r₁ = le 64 pid₂ := by
    simp only [r₁, x₀]
    rw [k1, poolName, Glaze.digest, first _ (by decide) _ _ (by norm_num), first _ (by decide) _ _ (by norm_num), pid₂,
      List.replicate_zero, List.append_nil]
  let pid := poolName K.kid r₀ r₁
  have e₁ : Ends (H.start O (.named r₀ x₀)) r₁ (out, .engines pid 1 (.inl e₀) (.inr [])) :=
    .get ((Eats.need l₁).then0 ((Eats.need (by
      show (r₁.drop (32 * K.j.val)).take 32 = x₀
      rw [k3, List.drop_left' (by simp), List.take_of_length_le lx.le])).then0 ((Eats.ends (p ▸ a1)).then0 (.pure ..))))
  have e₁' := a2.lift (p := fun a b => ∃ r y : Bytes, r.length < 2 ^ 32 ∧ Holder.pooling (H.engines O) r a = some (.ok y, b))
    (fun a => Ahead.Stage.engines pid a.1 (.inl a.2) (.inr [])) fun a b ⟨h1, h2, h3, y, h4⟩ => by
      refine ⟨.replicate ((Rig.width triangle 1 a.1 + 7) / 8) 0, y ++ [], by rwa [List.length_replicate], ends_pooling (y := (_, _)) ?_⟩
      rw [h1]
      unfold Holder.engines Holder.advance
      simp only [bind_assoc, none']
      rw [← List.append_nil (List.replicate _ _)]
      refine (Eats.need (by rw [r30]; simp; omega)).then0 ((Eats.take (by rw [Form.ofCoins, n30, if_pos h2]; exact List.length_replicate)).then
        ((Eats.take (n := 0) (m := []) rfl).done ((Eats.ends h4).then0 ((eats_sure rfl).then0 (.pure ..)))))
  let x : Ahead.Pool := ⟨pid, dg, [0], [], [], []⟩
  have e₂ : Ends (H.roots O seed (.engines pid 30 (.inl e) (.inr []))) r ([], .rooted x []) := by
    unfold Holder.roots Holder.advance
    simp only [bind_assoc, none']
    rw [← List.append_nil r]
    refine (Eats.need (by rw [r30]; simp)).then0 ((Eats.take (by rw [Form.ofCoins, n30, if_neg (by omega), if_pos rfl]; exact a3)).then
      ((Eats.take (n := 0) (m := []) rfl).done ((Eats.ends a4).then0 ((eats_sure rfl).then0 ?_))))
    simp only [pure_bind, Sum.elim_inr, if_neg off]
    exact .pure ..
  obtain ⟨y₃, e₃, lst, y, q₃⟩ : EndsIn (H.toss (.rooted x [])) (.replicate 64 0) fun r => ∃ lst y, r.2 = .tossed x lst y [] := by
    unfold Holder.toss
    simp only [if_neg off, bind_assoc, pure_bind]
    exact (Eats.take (by simp)).doneIn (.pure ⟨_, _, rfl⟩)
  obtain ⟨y₄, e₄, q₄⟩ : EndsIn (H.echo y₃.2) ([y, 0, 0].flatMap putF) fun r => r.2 = .ended ∧ r.1 ≠ [] := by
    rw [q₃]
    refine .get ((eats_sure (getAll_put [y, 0, 0])).then0In ((Eats.need (by simp)).then0In ?_))
    rw [if_neg off]
    refine .pure ⟨rfl, fun k => ?_⟩
    have := congrArg List.length k
    simp [Holder.both, Ahead.ofPool, Ahead.handedL, Eng.put_length] at this
  refine ⟨r₀, r₁, r, _, _, _, _, _, _, y₄.1, t, _, _, _, _, _, ?_, e₀', ends_pooling e₁, e₁', ends_pooling e₂, ends_pooling e₃,
    q₄.1 ▸ ends_pooling e₄, q₄.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, l₁, a3]
  exact ⟨show (Ahead.request _ _ ⟨false, 1, 1, 1⟩).length < _ by decide, by norm_num, by norm_num, by simp, by simp [putF_length]⟩

end Refine.PingoHelped.Witness
