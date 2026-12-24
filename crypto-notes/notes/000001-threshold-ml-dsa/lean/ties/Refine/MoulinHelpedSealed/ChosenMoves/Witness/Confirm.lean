import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Stores
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Beside
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Controls
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Limits
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Whole
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.LastRun
/-! # The byte after confirm on the code -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (Sc lvl lvl_out)
def Said1 (key : KeyInfo) {K : MoulinHelped.Kem} (y : Config (onBytes K Tri)) : Prop := let c := RealKem.plain (asRead y)
  Stored c.log key ∧ Budget c.log ∧ Capped c.log ∧ ¬ RealKem.Twice K (wire K Tri) (asRead y) ∧ ¬ Split y ∧ ∃ i ∈ Tri.members 1, ∃ x said,
    .step i 0 x said [] ∈ c.log.events ∧ said.word = .octets [1] ∧ said.mark = some (.reshare (Tri.members key.committee) key 1, one, 8) ∧
    ∀ j, ∀ k < 5, ∃ run x z n, .step j run x z n ∈ c.log.events ∧ z.mark = some (.reshare (Tri.members key.committee) key 1, one, k)
theorem last_with {P : Sit × Bid → Prop} (k₀ : ∀ j t p joins, Kind t → (Option.isSome joins → t ≠ tK) → P (j, .open p (encode (partsOf t)) 0 0 joins (roster 0) (roster 1)))
    (k₁ : ∀ t b n j p, Kind t → n < takesOf t j → P (j, .feed p (.reply (replyTo t b n j)))) (k₈ : ∀ key : KeyInfo, key.committee = 0 → ∀ b j, P (j, .feed 1 (.reply (replyTo (tH key) b 8 j)))) :
    ∃ g f l key, key.committee = 0 ∧ (∀ x ∈ l, P x) ∧ Said1 key (after (tableAt g f 0) l start) := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂⟩ := plots formPart
  obtain ⟨f, tb⟩ := tablePart S.g S.T (t₁ ▸ ok.ok.plain)
  obtain ⟨l₁, p₁, h₁⟩ := whole_with ok (formPart _ ok.kind) 0 (fun _ => .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)) (P := P)
    (fun j => k₀ j _ _ _ (.inl rfl) nofun) fun n j u => k₁ _ _ n j _ ok.kind u
  obtain ⟨l₂, p₂, h₂⟩ := whole_with ok' (formPart _ ok'.kind) 1 (fun j => .open 1 (encode (partsOf (tH S.key))) 0 0 (if j ∈ Tri.members 0 then none else some S.key) (roster 0) (roster 1)) (P := P)
    (fun j => k₀ j _ _ _ (t₂ ▸ ok'.kind) fun _ => nofun) fun n j u => k₁ _ _ n j _ ok'.kind u
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have a₁ : seats S.t = Tri.members 0 := t₁ ▸ MoulinHelped.ByteMove.Hand.Script.Kind.act rfl
  have a₂ : seats S'.t = univ := t₂ ▸ all_seats _
  have ne : one ≠ 0 := fun e => by have := congrFun e 0; revert this; decide
  have other (j : Sit) : j ∉ Tri.members 0 ↔ j ∈ Tri.members 1 := by revert j; decide
  let m : Mac := 0
  obtain ⟨a, q, -, st⟩ := tb m
  let x₁ : Bid := .feed 1 (.reply (replyTo S'.t (S'.B 8) 8 j₁))
  refine ⟨S.g, f, l₁ ++ l₂ ++ [(j₁, x₁)], S.key, home, fun x u => (List.mem_append.1 u).elim (fun u => (List.mem_append.1 u).elim (p₁ x) (p₂ x)) fun u => by
    rw [List.mem_singleton.1 u]; show P (j₁, .feed 1 (.reply (replyTo S'.t (S'.B 8) 8 j₁))); rw [t₂]; exact k₈ S.key home _ _, ?_⟩
  unfold Said1
  let M (t : Task Tri) (r : Dig) := t = tK ∧ r = 0 ∨ t = tH S.key ∧ r = one
  have z₁ := h₁ _ a S.T start M st q (fun j u i h out => by rw [t₁]; exact (q j).make (a₁ ▸ u) ..) (.inl (by rw [t₁]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₁]; nofun, fun j u d _ => by
      rw [t₁]
      refine ⟨_, ⟨fun _ => none, ∅⟩, .make (a₁ ▸ u), ?_, rfl⟩
      rw [Desk.holds, (formPart tK (.inl rfl)).shape]; exact if_pos rfl⟩
    ⟨⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl⟩, fun j u => by
      rw [level_none, if_pos u, Nat.zero_min]; exact ⟨rfl, fun _ _ => rfl, nofun, ⟨fun _ => none, ∅⟩, rfl⟩, fun _ _ => rfl, fun _ => id,
      fun l _ _ _ _ _ _ e => (by cases l <;> cases e), fun _ _ _ _ _ h => (nomatch h), fun _ => ⟨fun _ => List.nodup_nil, fun _ h => (nomatch h), fun _ _ => rfl⟩,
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
      refine ⟨?_, fun r w => ?_, nofun, ⟨fun _ => none, ∅⟩, (List.append_nil _).symm⟩ <;> by_cases x : j ∈ seats S.t
      exacts [(z₁.desk j x).armed, by rw [z₁.rest j x]; rfl, (z₁.desk j x).free r (.inl (by omega)), by rw [z₁.rest j x]; rfl], fun _ _ => rfl, fun _ => id, z₁.trusted, z₁.marks,
      fun j => ⟨(z₁.line j).1, fun k h => (by rw [t₂, (z₁.line j).2.2 _ (by rw [t₁]; exact ne)] at h; cases h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [level_none] at h; split_ifs at h <;> omega)⟩
  rw [show after (tableAt S.g f 0) (l₁ ++ l₂ ++ [(j₁, x₁)]) start = after (tableAt S.g f m) [(j₁, x₁)] (after (tableAt S.g f m) l₂ c) from
    (after_append ..).trans (by rw [after_append, hc]), after_cons]
  generalize after (tableAt S.g f m) l₂ c = c₀ at z₂ ⊢
  have dk := z₂.desk j₁ (a₂ ▸ mem_univ _)
  have lv' (j) (u : j ∈ Tri.members 1) : level S' 32 ∅ j = 9 := by rw [level_none, a₂, if_pos (mem_univ _), t₂, show takesOf (tH S.key) j = 8 from if_neg ((other j).2 u)]; rfl
  rw [lv' j₁ (by decide)] at dk
  obtain ⟨u, w, e, cl⟩ := st c₀ j₁ _ _ z₂.clear (.feed 1 (replyTo S'.t (S'.B 8) 8 j₁))
  have ls := last_step ok' t₂ (by decide : j₁ ∈ Tri.members 1) (g₂ ▸ q j₁) dk
  dsimp only [x₁] at ls ⊢
  rw [show ∀ c, after (tableAt S.g f m) [] c = c from fun _ => rfl, e]
  generalize eval (a j₁) (Desk.step j₁ W _ (Sum.inr (Order.feed 1 _))) = z at ls cl ⊢
  obtain ⟨wd, mk, tr⟩ := ls
  rw [t₂] at mk
  let L : Log (layered W) := (seen c₀).add (.step j₁ 0 (.inr (.copy 0 0)) z.1 [])
  show Stored L _ ∧ Budget L ∧ Capped L ∧ _
  have ran {t rid} (v : Ran L t rid) : M t rid := by
    obtain ⟨_, _, _, _, _, _, m, e⟩ := v
    rcases List.mem_cons.1 m with v | v
    · cases v; rw [mk] at e; cases e; exact .inr ⟨rfl, rfl⟩
    · exact (z₂.marks _ _ _ _ _ v).2 _ e
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  refine ⟨let ⟨i, r, x, y, n, u, v, _⟩ := key₁; ⟨i, r, x, y, n, .tail _ (z₂.kept u), v⟩, fun t rid v => ⟨j₀, ?_, fun u => ?_, ?_⟩,
    ⟨⟨one' _ 0 fun y ⟨_, v⟩ => (ran v).elim (·.2) (nomatch ·.1), one' _ one fun y ⟨_, _, _, v⟩ => (ran v).elim (nomatch ·.1) (·.2)⟩,
      fun _ _ _ _ _ _ v => (List.mem_cons.1 v).elim (fun u => by cases u) (fun v => by cases (z₂.marks _ _ _ _ _ v).1), trusted_add z₂.trusted _ _ fun t m => by rw [tr] at m; cases m⟩,
    fun ⟨i, _, x, u, y, v, _, w⟩ => w ((cl.made i x u).trans (cl.made i y v).symm), fun ⟨i, _, x, u, y, v, e, w⟩ => w ((cl.tops i x u).trans ((congrArg topOf e).trans (cl.tops i y v).symm)),
    j₁, by decide, _, z.1, .head _, wd, by rw [mk, home]; rfl, fun j k hk => ?_⟩
  · rcases ran v with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact mem_union_left _ (show j₀ ∈ Tri.members 0 by decide)
  · obtain ⟨e, u, w⟩ := List.mem_map.1 (show Event.corrupt j₀ ∈ (seen c₀).events by simpa [L, Log.Corrupt, Log.add] using u)
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact z₂.clear.clean _ u'
  · rw [ages_add _ _ _ _ _ _ (k := some 8) mk, if_neg fun u => absurd u.1 (by decide)]; exact (z₂.line _).1 _
  · obtain ⟨run, x, y, n, u, v⟩ := z₂.took j k (by rw [level_none, if_pos (a₂ ▸ mem_univ j), t₂]; unfold takesOf; dsimp only; split_ifs <;> omega)
    rw [t₂] at v
    exact ⟨run, x, y, n, .tail _ u, by rw [v, home]; rfl⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.MoulinHelpedSealed.Keys (upper_above)
open scoped ENNReal
variable {G : Setup} {α : Type}
variable {X : Tables} {e : (z : Spare G) → Spare.Ans G z} {seeds hedge : Party G → Dig} {spare : Party G × Party G → Dig}
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros privateOf)
theorem last_short (key : KeyInfo) (home : key.committee = 0) (b j) : Short (G := Tri) (.inr (.feed 1 (.reply (replyTo (tH key) b 8 j)))) := by
  show (replyTo ..).length < _
  have a : (common (tH key) b 8).length < 256 ^ 4 := short (.inr ⟨key, home, rfl⟩) b (fun _ => zeros 64) (fun _ => List.length_replicate) (by show 8 < 9; decide)
  have q : (privateOf (tH key) (F (tH key) 8) b (fun _ _ => zeros 1568) j).length < 2 ^ 40 := by
    have flat {β : Type} (l : List β) (u : β → Bytes) (k m : ℕ) (hl : l.length ≤ k) (hu : ∀ x ∈ l, (u x).length ≤ m) : (l.flatMap u).length ≤ k * m := by
      rw [List.length_flatMap]
      exact (List.sum_le_card_nsmul _ m fun y my => by obtain ⟨x, mx, rfl⟩ := List.mem_map.1 my; exact hu x mx).trans (by
        rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ hl)
    have ⟨a, h⟩ : (F (tH key) 8).length ≤ 8 ∧ ∀ f ∈ F (tH key) 8, (f.senders (tH key)).length ≤ 6 ∧ Form.size (f.piece (tH key)).1 ≤ 2 ^ 30 ∧ ¬ (f matches .packed _) := by
      simp [F, MoulinHelped.ByteMove.Hand.at', Task.rounds, tagTestRounds, Field.senders, Field.piece, olds', news'] <;> simp [Form.size, MoulinHelped.width]
    refine (flat _ _ 8 (6 * 2 ^ 31) a fun f m => ?_).trans_lt (by norm_num)
    obtain ⟨s, p, k⟩ := h f m
    refine flat _ _ 6 _ (by cases f <;> first | exact (k rfl).elim | exact (List.length_filter_le ..).trans s) fun j _ => ?_
    cases f <;> first | exact (k rfl).elim | (simp only [zeros, List.length_append, List.length_replicate, Byte.pack_length _, List.length_nil, Field.piece] at p ⊢; omega)
  have z : (if 8 ≤ 1 then [] else zeros 48).length ≤ 48 := by split_ifs <;> simp [zeros]
  have w : (zeros (64 * Seen.places (tH key))).length ≤ 384 := by rw [zeros, List.length_replicate]; simp [Seen.places]
  simp only [replyTo, List.length_append, show ∀ x, (le 4 x).length = 4 from fun _ => by simp [le]]
  omega
theorem confirms_holds : Confirms := fun wide => by
  let r : Rest := let X := Refine.Helped.Witness.tables; ⟨X.hx, X.ux, X.x128, X.more⟩
  obtain ⟨g, f, l, key, home, s, h⟩ := last_with (P := fun x => Short (G := Tri) (.inr x.2)) (fun _ => open_short) (fun t b n j p => feed_short t b n j p) last_short
  have len (x : Dig) : (Seen.kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have suits : Suits Tri Seen.kem := ⟨tri_laid,
    ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩
  let e : (z : Spare Tri) → Spare.Ans Tri z := fun x => tableAt g f 0 (.inr (.inr x))
  let d₀ : Refine.Helped.Drawn := fun | .inl z => g z | .inr x => f x
  have t : tab (tablesOf Seen.kem r d₀) e = tableAt g f 0 := funext fun z => by rcases z with z | z | z <;> rfl
  have same (l : List (Sit × Bid)) (s : ∀ x ∈ l, Short (G := Tri) (.inr x.2)) (c) (b : Base (tablesOf Seen.kem r d₀) e seed 0 0 c) :
      nexts (tablesOf Seen.kem r d₀) e seed 0 0 l c = Seen.after (tableAt g f 0) l c := by
    induction l generalizing c with
    | nil => rfl
    | cons x l ih =>
      refine (ih (fun y m => s y (by simp [m])) _ (next_base wishes b (bidding x)).1).trans (Eq.trans ?_ (after_cons _ x l c).symm)
      exact congrArg (Seen.after _ l) ((next_eq b x (s x (by simp))).trans (by rw [t]; rfl))
  have hE : Said1 key (nexts (tablesOf Seen.kem r d₀) e seed 0 0 l (first (tablesOf Seen.kem r d₀) seed 0 0)) := by
    rw [same l s _ first_base, show first (tablesOf Seen.kem r d₀) seed 0 0 = start by rw [first, show Tri.corrupt = ∅ from rfl, toList_empty]; rfl]; exact h
  refine ⟨Tri, tablesOf Seen.kem r d₀, l, key, 1, one, seed, 0, suits, by rw [home]; decide, ?_⟩
  obtain ⟨At, Mv, l₁, l₂, all⟩ := parts_at (X := tablesOf Seen.kem r d₀) using_holds making_holds moving_holds suits e seed 0 0
  obtain ⟨a₁, a₂, a₃, a₆, a₇, a₈⟩ := hE
  have R := follows wishes (At := At) (Mv := Mv) l₁ l₂ (fun i n k m => (all i n k m).1) (fun i n k m => (all i n k m).2) l
    (w := ⟨⟨([], ()), Tri.corrupt.toList.map .corrupt⟩, seed, 0, fun _ => {}, false⟩)
    ⟨first_base, by simp [first, ChosenMoves.seen, asRead, RealKem.plain, List.map_map, Function.comp_def], rfl, rfl, rfl, fun _ => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩ fun u => u.elim a₆ a₇
  exact ⟨R.sound, R.log ▸ a₁, R.log ▸ a₂, R.log ▸ a₃, R.log ▸ a₈⟩
end Refine.MoulinHelpedSealed.ChosenMoves
