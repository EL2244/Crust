import Rime.Estimates.Repair.Witness.Live.KeyWin
import Rime.Estimates.Repair.Witness.Live.MovePlay
import Rime.Estimates.Repair.Witness.Live.SignWhole
import Rime.Estimates.Witness.Live.SignJoin
noncomputable section
namespace Rime.Estimates.Repair.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Rime.Estimates.Live (vk0 rowW Good sess0 sess_support)
open Rime.Estimates.Live.Sign (Rowed Serves rowed serves ready_row)
open Rime.Estimates.Masked (setting)
attribute [local irreducible] keyCheck gaussianSample accept fine Masked.ready Masked.rest
theorem started_app {G : Setting} {T : Signer G} (a b : Play (Call.Reply (T := T))) :
    started (a ++ b) = started a ++ started b := List.filterMap_append
theorem keyed_append {G : Setting} {T : Signer G} {l l' : Play (Call.Reply (T := T))} {r : RecoveryData G} (h : KeyedAt l r)
    (hs : started (l ++ l') = started l) : KeyedAt (l ++ l') r := fun i hi => by
  obtain ⟨⟨m, rp, h₁, h₂⟩, h₃⟩ := h i hi
  exact ⟨⟨m, rp, by rw [hs]; exact h₁, List.mem_append_left _ h₂⟩, List.mem_append_left _ h₃⟩
section
variable [M : Caps] {y : Toy} (T : Signer y.G)
omit M in
theorem started_movePlay (q q₂ : Party y.G) (J : List (Party y.G)) : started (movePlay T q q₂ J) = [] := by
  simp [movePlay, started, gives]
omit M in
theorem made_movePlay (q q₂ : Party y.G) (J : List (Party y.G)) : made (movePlay T q q₂ J) = [q] := by
  simp [movePlay, made, gives]
variable {T} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem plays_key (hy : y.Fit) (hr : ∀ i, Honest i → Ready T sess i) (hs : ∀ x, sess x ∈ (T.law x).support) (c) {l s}
    (h : Goes (toyTable T sess fips) answer (keyState T) l s) : Plays (game T c) (keyPlay T ++ l) :=
  plays_of _ _ (toyTable_support T sess fips hs) (first_mem c) (goes_game c ((goes_key hy hr).append h))
omit M in
theorem made_keyMove (q q₂ : Party y.G) (J : List (Party y.G)) (l : KPlay T) (hl : made (keyPlay T ++ movePlay T q q₂ J ++ l) = made (keyPlay T ++ movePlay T q q₂ J)) :
    made (keyPlay T ++ movePlay T q q₂ J ++ l) = Live.honest y ++ [q] := by
  rw [hl, made_append, made_keyPlay, made_movePlay]
omit M in
theorem signers0_get {i : Party y.G} (hi : Honest i) :
    (signers0 y)[(Live.honest y).idxOf i]? = some (group0 y, held0 y i) := by
  simp only [signers0, List.getElem?_map, List.getElem?_idxOf (Live.mem_honest.2 hi), Option.map_some]
omit M in
theorem signers0_length : (signers0 y).length = (Live.honest y).length := List.length_map _
theorem move_signer (q q₂ : Party y.G) (J : List (Party y.G)) (i : Party y.G) (hi : Honest i) :
    (moveState T q q₂ J).signers[if i = q then (Live.honest y).length else (Live.honest y).idxOf i]? =
      some (group0 y, held0 y i) ∧
    (Live.honest y ++ [q])[if i = q then (Live.honest y).length else (Live.honest y).idxOf i]? = some i := by
  have lt := List.idxOf_lt_length_of_mem (Live.mem_honest.2 hi)
  by_cases e : i = q
  · subst e; simp [moveState, mst, signers0_length]
  · simp only [if_neg e, moveState, mst]
    rw [List.getElem?_append_left (by rw [signers0_length]; exact lt), signers0_get hi,
      List.getElem?_append_left lt, List.getElem?_idxOf (Live.mem_honest.2 hi)]; exact ⟨rfl, rfl⟩
omit M in
theorem made_keyMove0 (q q₂ : Party y.G) (J : List (Party y.G)) :
    made (keyPlay T ++ movePlay T q q₂ J) = Live.honest y ++ [q] := by
  rw [made_append, made_keyPlay, made_movePlay]
omit M in
theorem made_play5 : made (play5 T) = [] := by
  simp only [play5, play4, play3, play2, play1, List.cons_append, made_name, made_append, made_steps, made_starts,
    List.append_nil]
theorem moved_of (q q₂ : Party y.G) (hq : Honest q) (hq₂ : Honest q₂) (ne : q₂ ≠ q) (J : List (Party y.G)) (l : KPlay T)
    (s : State T) (hs : s.signers = (moveState T q q₂ J).signers) (hh : s.homes = (moveState T q q₂ J).homes)
    (hl : made (keyPlay T ++ movePlay T q q₂ J ++ l) = made (keyPlay T ++ movePlay T q q₂ J)) :
    ∃ m, Moved (keyPlay T ++ movePlay T q q₂ J ++ l) s (rec0 y) 0 q (helps q J) m (Live.honest y).length := by
  obtain ⟨pre, post, eh⟩ := List.append_of_mem (Live.mem_honest.2 hq)
  have hm := made_keyMove (T := T) q q₂ J l hl
  have hlen : pre.length < (Live.honest y).length := by rw [eh]; simp
  have sq := (move_signer (T := T) q q₂ J q hq).1
  rw [if_pos rfl] at sq
  have sp : (moveState T q q₂ J).signers[pre.length]? = some (group0 y, held0 y q) := by
    simp only [moveState, mst]
    rw [List.getElem?_append_left (by rw [signers0_length]; exact hlen)]
    simp [signers0, eh]
  refine ⟨pre.length, (), (cert0 y q).1, by simp [movePlay], fun x hx hxh => ?_, ⟨(offer q (helps q J)).map fun z => okv z.2, by simp [movePlay]⟩, ⟨keyPlay T ++
      (⟨.publish 0 (rec0 y) q, some ()⟩ :: gives T q (J.filter fun j => decide (Honest j)) ++
      [⟨.take 0 (rec0 y) q (helps q J), (some (cert0 y q).1, (offer q (helps q J)).map fun z => okv z.2, [])⟩]),
      [⟨.publish 0 (rec0 y) q₂, some ()⟩, ⟨.give (Live.honest y).length q₂ (), some (parcelOf q q₂)⟩] ++ l,
      by simp [movePlay], ?_⟩, ⟨play5 T ++ recovers T pre, recovers T post ++ movePlay T q q₂ J ++ l, ?_, ?_⟩,
    ⟨q₂, (), parcelOf q q₂, hq₂, ne, by simp [movePlay], by simp [movePlay]⟩, ?_, ?_, by rw [hs, sq]; rfl, by rw [hs, sq, sp]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hg : (⟨.give ((Live.honest y).idxOf j) q (), some (parcelOf j q)⟩ : (x : Call T) × x.Reply) ∈
        gives T q (J.filter fun j => decide (Honest j)) := List.mem_map.2 ⟨j, List.mem_filter.2 ⟨hj, by simpa using hxh⟩, rfl⟩
    refine ⟨(Live.honest y).idxOf j, ?_, by simp [movePlay, hg]⟩
    rw [hm, List.getElem?_append_left (List.idxOf_lt_length_of_mem (Live.mem_honest.2 hxh)),
      List.getElem?_idxOf (Live.mem_honest.2 hxh)]
  · rw [made_append, made_keyPlay]; simp [made, gives]
  · rw [keyPlay, eh]; simp [recovers, List.append_assoc]
  · rw [made_append, made_play5, made_recovers, List.nil_append]
  · rw [hh]; simp only [moveState, mst]
    rw [List.getElem?_append_left (by simp [homes0, signers0_length, hlen])]
    simp [homes0, signers0, eh, held0]
  · rw [hh]; simp [moveState, mst, homes0, signers0_length]
end
variable {ρ : Row} (h : Good ρ) (hc : Live.Sign.Coins ρ) (hK : 0 < ρ.K) (ht : ρ.t ≤ 9)
include h hc hK ht
abbrev After (ρ : Row) (C : Finset (Fin ρ.n)) (i₀ : Fin ρ.n) (M : Caps) (E : Play (Call.Reply (T := (Masked.signer ρ (rowW ρ C i₀ fun _ => 0)))) →
    State (Masked.signer ρ (rowW ρ C i₀ fun _ => 0)) → Prop) : Prop :=
  ∀ l s, Goes (toyTable (Masked.signer ρ (rowW ρ C i₀ fun _ => 0)) sess0 fun _ => fine) answer
    (keyState (y := rowToy ρ C i₀ (rowF ρ fun _ => 0)) (Masked.signer ρ (rowW ρ C i₀ fun _ => 0))) l s →
      E (keyPlay (y := rowToy ρ C i₀ (rowF ρ fun _ => 0)) (Masked.signer ρ (rowW ρ C i₀ fun _ => 0)) ++ l) s
theorem whole_on {C : Finset (Fin ρ.n)} {i₀ : Fin ρ.n} (few : #C < ρ.t) (M : Caps) {E : _ → Prop}
    (hE : After ρ C i₀ M fun l _ => E l) :
    ∃ l, E l ∧ Keyed l ∧ Session l := by
  let y := rowToy ρ C i₀ (rowF ρ fun _ => 0)
  let T := Masked.signer ρ (rowW ρ C i₀ fun _ => 0)
  have r := rowed h hc hK ht
  obtain ⟨S⟩ := r.quorum (rowW ρ C i₀ fun _ => 0)
  have hS : #C < #S.1 := by rw [S.2]; exact few
  obtain ⟨i, hiS, hiC⟩ := exists_mem_notMem_of_card_lt_card hS
  have e := Sign.session_run (toyTable T sess0 fun _ => fine) r
    (toyTable_support T _ _ (sess_support _)) (fun _ => rfl) (pre := keyPlay (y := y) T) (s := keyState (y := y) T)
    (fun _ => rfl) rfl (group0 y) S (fun i => (Live.honest y).idxOf i) ⟨i, hiS, hiC⟩
    fun i _ hi => ⟨held0 y i, (key_signers (y := y) (T := T) i hi).1, (key_signers (y := y) (T := T) i hi).2.1, rfl, serves h few 0,
      ready_row h i fun j => if j = i then (held0 y i).rootKey else (held0 y i).pairKeys j⟩
  obtain ⟨l, s', go, e⟩ := e
  refine ⟨keyPlay (y := y) T ++ l, ?_, ⟨rec0 y, keyed_append (keyed_key (y := y) (T := T)) e.2.2.2.1⟩, S, _, e.2.2.2.2⟩
  exact hE _ _ go
theorem whole_row {C : Finset (Fin ρ.n)} {i₀ : Fin ρ.n} (few : #C < ρ.t) (M : Caps) (c) :
    ∃ l, Plays (game (M := M) (Masked.signer ρ (rowW ρ C i₀ fun _ => 0)) c) l ∧ Keyed l ∧ Session l :=
  whole_on h hc hK ht few M fun _ _ go => plays_key (y := rowToy ρ C i₀ (rowF ρ fun _ => 0)) (h.fit ..)
    (fun i _ => passes h sess0 rfl i) (sess_support _) c go
theorem moves_on {C : Finset (Fin ρ.n)} {i₀ : Fin ρ.n} (few : #C < ρ.t) (hi : i₀ ∉ C) (hn : #C + 2 ≤ ρ.n) (hn' : ρ.t + 1 ≤ ρ.n)
    (M : Caps) (hM : Roomy M ρ.t) {E} (hE : After ρ C i₀ M E) :
    ∃ l s r k q ps m n, E l s ∧ KeyedAt l r ∧
      Honest q ∧ k < M.devices ∧ Helpers ρ.t q ps ∧ (∃ x ∈ ps, Honest x.1) ∧ Moved l s r k q ps m n ∧
      ∃ S sig, q ∈ S.1 ∧ sig q = n ∧ SessionOf l S sig := by
  let y := rowToy ρ C i₀ (rowF ρ fun _ => 0)
  let T := Masked.signer ρ (rowW ρ C i₀ fun _ => 0)
  have r := rowed h hc hK ht
  have hy : y.Fit := h.fit ..
  have hq : Honest (G := y.G) i₀ := hi
  obtain ⟨q₂, -, hq₂⟩ := exists_mem_notMem_of_card_lt_card (s := insert i₀ C) (t := (univ : Finset (Fin ρ.n)))
    (by rw [card_univ, Fintype.card_fin]; exact (card_insert_le _ _).trans_lt (by omega))
  have ne : q₂ ≠ i₀ := fun e => hq₂ (e ▸ mem_insert_self _ _)
  have hq₂' : Honest (G := y.G) q₂ := fun m => hq₂ (mem_insert_of_mem m)
  let J : List (Fin ρ.n) := ((List.finRange ρ.n).filter (· ≠ i₀)).take ρ.t
  have hJl : J.length = ρ.t := by
    have e : ((List.finRange ρ.n).filter (· ≠ i₀)).toFinset = (univ : Finset (Fin ρ.n)).erase i₀ := by ext j; simp
    have hf : ((List.finRange ρ.n).filter (· ≠ i₀)).length = ρ.n - 1 := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), e, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin]
    rw [List.length_take, hf]; omega
  have nd : J.Nodup := ((List.nodup_finRange _).filter _).sublist (List.take_sublist _ _)
  have hqJ : i₀ ∉ J := fun m => by have := (List.mem_filter.1 (List.mem_of_mem_take m)).2; simp at this
  have hhon : ∃ j ∈ J, j ∉ C := by
    obtain ⟨j, a, b⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := J.toFinset)
      (by rw [List.toFinset_card_of_nodup nd, hJl]; exact few)
    exact ⟨j, List.mem_toFinset.1 a, b⟩
  obtain ⟨S', sub', e'⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n)).erase i₀) (n := ρ.t - 1)
    (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  let S : SignerSet (setting ρ (rowW ρ C i₀ fun _ => 0)) := ⟨insert i₀ S', by
    rw [card_insert_of_notMem (fun m => by simpa using sub' m), e']; change ρ.t - 1 + 1 = ρ.t; omega⟩
  have gm := goes_move (M := M) (y := y) (T := T) (sess := sess0) (fips := fun _ => fine) hy (by change ρ.t + 1 ≤ ρ.n; exact hn')
    (fun i _ => passes h sess0 rfl i) hM i₀ q₂ hq hq₂' ne J nd hJl hqJ
  have e := Sign.session_run (toyTable T sess0 fun _ => fine) r (toyTable_support T _ _ (sess_support _)) (fun _ => rfl)
    (pre := keyPlay (y := y) T ++ movePlay (y := y) T i₀ q₂ J) (s := moveState (y := y) T i₀ q₂ J)
    (fun _ => rfl) rfl (group0 y) S
    (fun i => if i = i₀ then (Live.honest y).length else (Live.honest y).idxOf i)
    ⟨i₀, mem_insert_self _ _, hq⟩
    fun i _ hi' => ⟨held0 y i, (move_signer (y := y) (T := T) i₀ q₂ J i hi').1,
      by rw [made_keyMove0 (y := y) (T := T)]; exact (move_signer (y := y) (T := T) i₀ q₂ J i hi').2, rfl, serves h few 0,
      ready_row h i fun j => if j = i then (held0 y i).rootKey else (held0 y i).pairKeys j⟩
  obtain ⟨l, s', go, e⟩ := e
  have hmv0 := moved_of (y := y) (T := T) i₀ q₂ hq hq₂' ne J l s' e.1 e.2.1 e.2.2.1
  obtain ⟨m, hmv⟩ := hmv0
  obtain ⟨j, hj, hjC⟩ := hhon
  have sess := e.2.2.2.2
  have hst : started (keyPlay (y := y) T ++ (movePlay (y := y) T i₀ q₂ J ++ l)) = started (keyPlay (y := y) T) := by
    have h1 := e.2.2.2.1
    simp only [started_app, started_movePlay (y := y) T i₀ q₂ J, List.append_nil, List.nil_append] at h1 ⊢; exact h1
  simp only [List.append_assoc] at hmv sess
  refine ⟨keyPlay (y := y) T ++ (movePlay (y := y) T i₀ q₂ J ++ l), s', rec0 y, 0, i₀, helps (y := y) i₀ J, m,
    (Live.honest y).length, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hE _ _ (gm.append go)
  · exact keyed_append (keyed_key (y := y) (T := T)) hst
  · exact hq
  · have := hM.1; omega
  · refine ⟨by simp [helps, hJl], by simpa [helps, Function.comp_def] using nd, fun x hx => ?_⟩
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hx; exact fun e => hqJ (e ▸ hj')
  · exact ⟨(j, parcelOf (y := y) j i₀), List.mem_map.2 ⟨j, hj, rfl⟩, hjC⟩
  · exact hmv
  · exact ⟨S, _, mem_insert_self _ _, by simp, sess⟩
theorem moves_row {C : Finset (Fin ρ.n)} {i₀ : Fin ρ.n} (few : #C < ρ.t) (hi : i₀ ∉ C) (hn : #C + 2 ≤ ρ.n) (hn' : ρ.t + 1 ≤ ρ.n)
    (M : Caps) (hM : Roomy M ρ.t) (c) :
    ∃ l s r k q ps m n, Ends (game (M := M) (Masked.signer ρ (rowW ρ C i₀ fun _ => 0)) c) l s ∧ KeyedAt l r ∧
      Honest q ∧ k < M.devices ∧ Helpers ρ.t q ps ∧ (∃ x ∈ ps, Honest x.1) ∧ Moved l s r k q ps m n ∧
      ∃ S sig, q ∈ S.1 ∧ sig q = n ∧ SessionOf l S sig :=
  moves_on h hc hK ht few hi hn hn' M hM fun _ _ go => ends_key (M := M) (y := rowToy ρ C i₀ (rowF ρ fun _ => 0)) (h.fit ..)
    (fun i _ => passes h sess0 rfl i) (sess_support _) c go
end Rime.Estimates.Repair.Live
