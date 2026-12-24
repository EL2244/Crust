import Refine.AllLive.Witness.Win
import Refine.AllLive.Witness.Limits
import Refine.AllLive.Statement.Headed
import Refine.AllLive.Proof.Link.GameMoves
/-! # The game with heads can be won, and a head decides whether a session is bound -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive hiding Claim
open AllLive.Witness (row seedOf signer₀ committed₀ session₀)
open Rime.Live.Sign (mem_unif)
open Shared.Games.Roster.Core.Wit (chance_pos)
attribute [local irreducible] deal commit load reveal

theorem returned_map {α β : Type} (x : Result α) (f : α → β) : returned (do let a ← x; ok (f a)) = (returned x).map f := by
  by_cases h : ∃ a, x = ok a
  · obtain ⟨a, rfl⟩ := h
    rw [bind_tc_ok, returned_ok, returned_ok]; rfl
  · rw [returned, returned, dif_neg h, dif_neg fun ⟨_, e⟩ => h ((bind_ok e).imp fun _ e => e.1)]; rfl
/-- The forger of Winnable wins with a chance above zero. -/
theorem bettor_wins (K : Calls Y₀) : ∃ σ, 0 < chance K (bettor σ) := by
  obtain ⟨σ, hσ⟩ := accepted
  refine ⟨σ, ?_⟩
  rw [(carried Y₀ K (bettor σ) row_mem).2.1]
  have fit : Function.Injective (merged (G := Y₀.G) keyOfParty fun _ => fixed 1568 (alloc.vec.Vec.new U8).val) := keyOfParty_injective
  refine chance_pos g₀_mem ⟨(shown (G := Y₀.G) keyOfParty, seedOf, 0, .start), (([], [], Fips204.decodeSig σ),
    seedOf, 0, ⟨true, some dealt₀, fun _ => none, [], []⟩), ⟨seedOf, mem_unif _, 0, mem_unif _, rfl⟩, ?_, ?_⟩
  · have good : firstBad φ₀ (List.ofFn fun i : row.Party => if i ∈ Y₀.C then bytes (alloc.vec.Vec.new U8).val
        else (shown (G := Y₀.G) keyOfParty i).elim [] bs) = none :=
      keys_good (congrArg List.ofFn (funext fun i => by
        rw [if_neg (Finset.notMem_empty i), show shown (G := Y₀.G) keyOfParty i = some (keyOfParty i) from if_neg (Finset.notMem_empty i),
          Option.elim_some]))
    unfold toModel bettor
    simp only [Prog.serve, front, Bool.false_eq_true, if_false, good]
    refine path_ask (r := (some (record₀, fun _ => parcel₀), seedOf, 0, ⟨true, some dealt₀, fun _ => none, [], []⟩)) ?_ ?_
    swap
    · refine path_ask rfl ?_
      exact rfl
    simp only [answer, State.start, Bool.false_eq_true, if_false, value_map]
    exact congrArg (fun d : Option (Dealt row φ₀.kem) => (d.map fun d => (d.record, d.parcels), seedOf, (0 : Dig),
      (⟨true, d, fun _ => none, [], []⟩ : State Y₀.G))) (deal₀ 0 fit)
  · have e := path_value g₀ (verdict (G := Y₀.G) ([], [], Fips204.decodeSig σ) ⟨true, some dealt₀, fun _ => none, [], []⟩)
    rwa [show value g₀ (verdict (G := Y₀.G) ([], [], Fips204.decodeSig σ) ⟨true, some dealt₀, fun _ => none, [], []⟩) = true from ?_] at e
    simp only [verdict, value_bind, value_pure, at_expandA]
    exact decide_eq_true ⟨hσ, Nat.zero_lt_succ _, fun _ => ⟨⟨0, by decide⟩, by simp, by simp⟩⟩
theorem winnableHeads : WinnableHeads := by
  obtain ⟨K⟩ := playable Y₀ row_mem
  obtain ⟨σ, h⟩ := bettor_wins K
  refine ⟨Y₀, K, fun _ => .ask (.inr (.deal fun _ => alloc.vec.Vec.new U8, blank)) fun _ => .ret ([], [], σ), row_mem, by decide,
    h.trans_eq (congrArg above (funext fun g => congrArg (fun p : PMF Bool => p true) (congrArg (unif _).bind (funext fun seeds =>
      congrArg (unif _).bind (funext fun coins => congrArg (unif _).bind (funext fun d => congrArg (Option.elim _ _) (funext fun own => ?_)))))))⟩
  simp only [bettor, lawWith, host, hostHeads, PMF.monad_map_eq_map, PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_map]
  refine congrArg _ (funext fun f => ?_)
  simp only [serveHeads, Table.start, returned_map]
  cases returned (serve (X := K.X g d) seeds coins f _ _) <;> rfl
section
variable [all_live.Ext] {R : (r : Row) → Links r} (M : Claims φ₀ O₀ R) (P : PartyHeads φ₀ O₀ R) (i : row.Party)
include M
theorem deals : ∃ (record : alloc.vec.Vec U8) (l : List Bytes), bytes record.val = recordBytes row record₀ ∧ ∀ f keys,
    serve (Y := Y₀) seedOf 0 f (.deal keys) ⟨false, none, fun _ => none, [], [], false⟩ = ok (.gave l, ⟨true, record, fun _ => none, [], [], false⟩) := by
  obtain ⟨own, eo, ho⟩ := enrolled_ok (Y := Y₀) M seedOf
  obtain ⟨x, ex, hx⟩ := find_ok (Y := Y₀) M row_mem
  have fit : (List.ofFn own).length ≤ Usize.max := by have := usize_big; rw [List.length_ofFn]; exact le_trans (by decide) this
  have list (keys : Y₀.r.Party → alloc.vec.Vec U8) : listed (List.ofFn fun j => if j ∈ Y₀.C then keys j else own j) = ok (.from (List.ofFn own) fit) := by
    rw [show (fun j => if j ∈ Y₀.C then keys j else own j) = own from funext fun j => if_neg (Finset.notMem_empty j)]; exact dif_pos fit
  have all : owned (Slice.from (List.ofFn own) fit).val = List.ofFn fun j => bs (keyOfParty j) := by
    simp only [owned, Slice.from_val, List.map_ofFn, Function.comp_def, ho]; rfl
  obtain ⟨res, e1, k⟩ := WP.spec_imp_exists (M.deal row row_mem x hx (.from (List.ofFn own) fit) (arr 64#usize (0 : Dig)))
  rw [if_neg (by simp), keys_good all] at k
  dsimp only at k
  rw [show (fun j : row.Party => fix 1568 ((owned (Slice.from (List.ofFn own) fit).val).getD j.val [])) = keyOfParty from
    funext fun j => by rw [keys_at all j.val j.isLt]; exact fix_ofFn _, show run O₀ _ = some dealt₀ from deal₀ _ keyOfParty_injective] at k
  obtain ⟨⟨record, parcels⟩, rfl, k1, -⟩ := k
  exact ⟨record, _, k1, fun _ _ => by simp only [serve, Bool.false_eq_true, if_false, eo, list, ex, e1, bind_tc_ok, Option.elim_some]; rfl⟩
theorem loads {record : alloc.vec.Vec U8} (k1 : bytes record.val = recordBytes row record₀) : ∃ parcel y, (R row).signer y (signer₀ i) ∧
    party.Signer.load (arr 64#usize (seedOf i)) (u16 (i.val + 1)) record.deref parcel = ok (.Ok y) := by
  obtain ⟨pl, pp⟩ := parcelOf_parcelBytes (r := row) parcel₀
  obtain ⟨parcel, hp⟩ := holds_slice (parcelBytes parcel₀) (by rw [pl]; decide)
  have iv : (u16 (i.val + 1)).val = i.val + 1 := u16_val (by have : i.val < 5 := i.isLt; omega)
  obtain ⟨res, e2, -, k⟩ := WP.spec_imp_exists (M.load (arr 64#usize (seedOf i)) (u16 (i.val + 1)) record.deref parcel)
  have k := k row row_mem record₀ fits₀ (by rw [deref_val]; exact k1)
  rw [dif_neg (by rw [iv]; have := i.isLt; omega), if_neg (not_not.2 ((bytes_length _).symm.trans (hp ▸ pl)))] at k
  simp only [iv, Nat.add_sub_cancel, Fin.eta, hp, pp] at k
  rw [show run O₀ _ = some (signer₀ i) from load₀ i _] at k
  obtain ⟨y, rfl, hy, -⟩ := k
  exact ⟨parcel, y, hy, e2⟩
include P
theorem commits {y} (hy : (R row).signer y (signer₀ i)) : ∃ ask c v, (R row).committed c (signer₀ i) committed₀ ∧
    link.Signer.commit ⟨y⟩ ask (arr 48#usize (0 : Seed)) = ok (.Ok (c, v)) := by
  obtain ⟨ask, ha⟩ := holds_slice (List.replicate 32 0) (by decide)
  obtain ⟨out, e3, k⟩ := WP.spec_imp_exists (P.commit row row_mem ⟨y⟩ _ hy ask (arr 48#usize (0 : Seed)))
  rw [if_neg (not_not.2 ((bytes_length _).symm.trans (ha ▸ List.length_replicate)))] at k
  obtain ⟨res, er, k⟩ := k
  obtain ⟨_, er', m⟩ := WP.spec_imp_exists (M.commit row row_mem y _ hy (arr 48#usize (0 : Seed)))
  cases Heads.same_result er er'
  rw [seed_arr, show run (κ := φ₀) O₀ (commit (signer₀ i) 0) = _ from commit₀ i 0] at m
  obtain ⟨⟨c, v⟩, rfl, hc, -⟩ := m
  obtain ⟨⟨c', v'⟩, rfl, rfl, -⟩ := k
  exact ⟨ask, c', v', hc, e3⟩
theorem reveals {y c'} (hy : (R row).signer y (signer₀ i)) (hc : (R row).committed c' (signer₀ i) committed₀) (b : Fin 256) :
    ∃ r : Slice U8, bytes (body r).val = List.replicate (revealLen row) 0 ∧ ∃ z,
      link.Signer.reveal ⟨y⟩ c' r blank blank = ok (if b = 0 then .Ok z else .Err .Refused) := by
  obtain ⟨r, hr⟩ := holds_slice (List.replicate 32 b ++ List.replicate (revealLen row) 0) (by
    rw [List.length_append, List.length_replicate, List.length_replicate]; decide)
  have hb : bytes (body r).val = List.replicate (revealLen row) 0 := by
    rw [Heads.body_val, bytes_drop, hr, List.drop_left' List.length_replicate]
  have q : revealOf row (bytes (body r).val) = (0, 0) := by
    rw [hb]; exact Prod.ext (funext fun _ => part_zeros ..) (wrapsAt_zeros ..)
  obtain ⟨out, eo, k⟩ := WP.spec_imp_exists (P.reveal row row_mem ⟨y⟩ _ c' hy (.inl ⟨_, _, hc⟩) r blank blank)
  obtain ⟨res, er, j⟩ := WP.spec_imp_exists (M.reveal row row_mem y _ c' _ _ hy hc (body r) blank blank)
  rw [if_neg (Tie.own _), if_neg (not_not.2 ((bytes_length _).symm.trans (hb ▸ List.length_replicate)))] at j
  simp only [q, Heads.blank_val, Slice.length, bytes_nil] at j
  rw [if_neg fun c => c rfl, if_neg (by decide)] at j
  obtain ⟨e, ee, ⟨w, o⟩, rfl, j1, j2, -⟩ := j
  cases (reveal₀ i).symm.trans ee
  rw [if_neg (by rw [Slice.length, ← bytes_length, hr, List.length_append, List.length_replicate]; omega)] at k
  obtain ⟨_, er', k⟩ := k
  cases Heads.same_result er er'
  have z : short (dig w.session) 1 = List.replicate 32 0 := by rw [show dig w.session = 0 from j2]; decide
  dsimp only at k
  have pre : List.replicate 32 0 <+: List.replicate 32 b ++ List.replicate (revealLen row) 0 ↔ 0 = b := by
    rw [List.prefix_iff_eq_take, List.length_replicate, List.take_left' List.length_replicate, List.replicate_right_inj]
    decide
  simp only [z, hr, pre] at k
  by_cases c : b = 0
  · rw [if_neg (not_not.2 c.symm)] at k
    obtain ⟨⟨w', o'⟩, rfl, rfl, -⟩ := k
    exact ⟨r, hb, (w', o'), by rw [if_pos c, eo]⟩
  · rw [if_pos fun e => c e.symm] at k
    exact ⟨r, hb, (w, o), by rw [if_neg c, eo, k]⟩
end
theorem bothHeads_of (h : Wraps) : BothHeads := by
  let _ := calls φ₀ O₀
  obtain ⟨R, _, ⟨M, -⟩, P, -⟩ := h φ₀ O₀ computes₀
  let i : row.Party := ⟨0, by decide⟩
  obtain ⟨record, l, k1, e1⟩ := deals M
  obtain ⟨parcel, y, hy, e2⟩ := loads M i k1
  obtain ⟨ask, c, v, hc, e3⟩ := commits M P i hy
  obtain ⟨r, b, ⟨w, o⟩, e⟩ := reveals M P i hy hc 0
  obtain ⟨r', b', _, e'⟩ := reveals M P i hy hc 1
  rw [if_pos rfl] at e
  rw [if_neg (by decide)] at e'
  let s₁ : Play Y₀ := ⟨true, record, fun _ => none, [], [], false⟩
  let s₂ : Play Y₀ := { s₁ with signers := Function.update s₁.signers i y }
  let s₃ : Play Y₀ := { s₂ with states := [(i, y, .committed c)] }
  let nm : ℕ → Array U8 64#usize := fun _ => arr _ 0
  have r1 : Table.Reached (Y := Y₀) seedOf 0 (s₁, nm) := .step (f := 0) (y := (.deal fun _ => record, ask)) (z := (.gave l, s₁, nm)) .start
    (by simp only [serveHeads, Table.start, e1, bind_tc_ok]; rfl)
  have r2 : Table.Reached (Y := Y₀) seedOf 0 (s₂, nm) := .step (f := 0) (y := (.load i parcel, ask)) (z := (.gave [], s₂, nm)) r1
    (by simp only [serveHeads, serve, s₁, Finset.notMem_empty, not_false_eq_true, and_self, if_true, e2, bind_tc_ok]; rfl)
  have r3 : Table.Reached (Y := Y₀) seedOf 0 (s₃, nm) := .step (f := 0) (y := (.commit i, ask)) (z := (.gave [bytes v.val], s₃, nm)) r2
    (by simp only [serveHeads, s₂, s₁, Function.update_self, List.length_nil, Nat.ofNat_pos, if_true, e3, bind_tc_ok]; rfl)
  have room : Room (G := Y₀.G) s₃.bound i := Nat.one_pos
  have here : s₃.states[0]? = some (i, y, .committed c) := rfl
  refine ⟨Y₀, O₀, _, computes₀, row_mem, seedOf, 0, _, r3, 0, r, r', blank, blank, Slice.ext _ _ (bytes_injective (b.trans b'.symm)),
    fun f u => ⟨⟨(.gave [bytes o.val], { s₃ with
      states := s₃.states.set 0 (i, y, .revealed w), bound := [(i, dig w.session, bytes blank.val, bytes blank.val)] }, nm), ?_, List.cons_ne_nil _ _⟩,
      (.refused .refused, { s₃ with states := s₃.states.set 0 (i, y, .spent) }, nm), ?_, rfl, rfl⟩⟩
  · simp only [serveHeads, here, if_pos room, e, bind_tc_ok]; rfl
  · simp only [serveHeads, here, if_pos room, e', bind_tc_ok]; rfl
end AllLive.Tie.Witness
