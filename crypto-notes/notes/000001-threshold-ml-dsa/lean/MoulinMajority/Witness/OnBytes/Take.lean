import MoulinMajority.Witness.OnBytes.Kit
import MoulinMajority.Witness.OnBytes.Roster
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness
open Common (Layer Game Nothing)
variable {G : Setup}

theorem first_mem (k : Kit G) (g : Tab k) (x : Party G → Dig) :
    (((fun h => (k.K.gen (x h)).1), ((({ pk := fun h => (k.K.gen (x h)).1 } : Wires G), (), GameState.init),
      ({ pk := fun h => (k.K.gen (x h)).1 } : Safe G), (x, []))) : (Party G → Bytes) × St k) ∈
      (fixed g (raise ((Γ k).first ()))).support := by
  have e : fixed g (raise ((Γ k).first ())) = (unif (Party G → Dig)).bind fun x => PMF.pure (((fun h => (k.K.gen (x h)).1),
      ((({ pk := fun h => (k.K.gen (x h)).1 } : Wires G), (), GameState.init), ({ pk := fun h => (k.K.gen (x h)).1 } : Safe G), (x, []))) :
        (Party G → Bytes) × St k) :=
    rfl
  rw [e]
  refine (PMF.mem_support_bind_iff _ _ _).2 ?_
  exact ⟨x, by simp, (PMF.mem_support_pure_iff _ _).2 rfl⟩

def fairTab (k : Kit G) : Tab k := fun z => ((Γ k).ν z).support_nonempty.some
theorem fair_tab (k : Kit G) : Fair k (fairTab k) := fun z => ((Γ k).ν z).support_nonempty.some_mem

def rosterOf (a b c tail : Bytes) : Bytes := [3, 3, 97] ++ (a ++ (b ++ (c ++ tail)))

theorem keyAt_rosterOf_zero {a b c tail : Bytes} (ha : a.length = 1568) : keyAt (rosterOf a b c tail) 0 = a := by
  simp [keyAt, rosterOf, List.drop_append, ha]
theorem keyAt_rosterOf_one {a b c tail : Bytes} (ha : a.length = 1568) (hb : b.length = 1568) :
    keyAt (rosterOf a b c tail) 1 = b := by
  simp [keyAt, rosterOf, ha, hb]
theorem keyAt_rosterOf_two {a b c tail : Bytes} (ha : a.length = 1568) (hb : b.length = 1568) (hc : c.length = 1568) :
    keyAt (rosterOf a b c tail) 2 = c := by
  simp [keyAt, rosterOf, List.drop_append, List.take_append, ha, hb, hc]

section
variable {a b c tail : Bytes} (ha : a.length = 1568) (hb : b.length = 1568) (hc : c.length = 1568)
include ha hb hc
theorem keys_rosterOf : (List.range 3).map (keyAt (rosterOf a b c tail)) = [a, b, c] := by
  simp [List.range_succ, keyAt, rosterOf, List.drop_append, List.take_append, ha, hb, hc]

theorem read_rosterOf (ht : tail.length = 96) (hn : [a, b, c].Nodup) : ReadRoster (rosterOf a b c tail) := by
  refine ⟨3, 3, rfl, le_rfl, le_rfl, by norm_num, ?_, ?_⟩
  · simp [rosterOf, ha, hb, hc, ht]
  · rw [keys_rosterOf ha hb hc]; exact hn
end

def seat3 (n : ℕ) (h : n < 3) : Party (small 1) := ⟨n, h⟩
def seedOf (i : Party (small 1)) : Dig := fun _ => ⟨i.val, by have := i.2; simp only [small] at this; omega⟩
def pkOf (i : Party (small 1)) : Bytes := (plainKem.gen (seedOf i)).1

theorem pkOf_len (i : Party (small 1)) : (pkOf i).length = 1568 := by
  simp only [pkOf, plainKem, List.length_append, List.length_ofFn, List.length_replicate]
theorem pkOf_zero (i : Party (small 1)) : (pkOf i)[0]? = some (seedOf i 0) := by
  have h : 0 < (List.ofFn (seedOf i)).length := by simp
  simp only [pkOf, plainKem, List.getElem?_append_left h, List.getElem?_ofFn]
  simp
theorem pkOf_inj {i j : Party (small 1)} (h : pkOf i = pkOf j) : i = j := by
  have := congrArg (·[0]?) h
  simp only [pkOf_zero, Option.some.injEq, seedOf, Fin.mk.injEq] at this
  exact Fin.ext this
def flat (b : Fin 256) : Bytes := List.replicate 1568 b
theorem flat_len (b : Fin 256) : (flat b).length = 1568 := List.length_replicate
theorem flat_ne (b : Fin 256) (hb : 3 ≤ b.val) (i : Party (small 1)) : flat b ≠ pkOf i := by
  intro h
  have := congrArg (·[0]?) h
  have hi := i.2
  simp only [small] at hi
  rw [pkOf_zero] at this
  simp only [flat, List.getElem?_replicate] at this
  rw [if_pos (by norm_num)] at this
  have hv := congrArg Fin.val (Option.some.inj this)
  simp only [seedOf] at hv
  omega
theorem flat_inj {a b : Fin 256} (h : flat a = flat b) : a = b := by
  have := congrArg (·[0]?) h
  simp only [flat, List.getElem?_replicate, show (0 : ℕ) < 1568 by norm_num, if_true, Option.some.injEq] at this
  exact this

theorem pkOf_ne {i j : Party (small 1)} (h : i ≠ j) : pkOf i ≠ pkOf j := fun e => h (pkOf_inj e)

def w0 : Wires (small 1) := { pk := pkOf }
def s0 : St plainKit := ((w0, (), GameState.init), ({ pk := pkOf } : Safe (small 1)), (seedOf, []))
theorem reached_s0 : Reached plainKit (fairTab plainKit) pkOf s0 :=
  ⟨s0, [], first_mem plainKit (fairTab plainKit) seedOf, .nil _⟩

def key1 : Bytes := pkOf (seat3 1 (by norm_num))
def key2 : Bytes := pkOf (seat3 2 (by norm_num))
def data0 : Bytes := rosterOf (flat 255) key1 key2 (List.replicate 96 0)

theorem seat3_ne {m n : ℕ} {hm : m < 3} {hn : n < 3} (h : m ≠ n) : seat3 m hm ≠ seat3 n hn :=
  fun e => h (congrArg Fin.val e)
theorem keys_ne : key1 ≠ key2 := pkOf_ne (seat3_ne (by norm_num))
theorem key1_len : key1.length = 1568 := pkOf_len _
theorem key2_len : key2.length = 1568 := pkOf_len _
theorem nodup3 {a b c : Bytes} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : [a, b, c].Nodup := by
  simp [List.nodup_cons, h1, h2, h3]

theorem read_data0 : ReadRoster data0 :=
  read_rosterOf (flat_len _) key1_len key2_len List.length_replicate
    (nodup3 (flat_ne 255 (by norm_num) _) (flat_ne 255 (by norm_num) _) keys_ne)

theorem ok_data0 (y : Bytes) : RosterOk plainKit w0 0 data0 y := by
  have hn : #((small 1).members 0) = 3 := by rw [small_on_zero, small_card_univ]
  refine ⟨?_, ?_, ?_, by simp [w0], fun x hx => by simp [w0] at hx, fun j _ => ?_⟩
  · rw [hn]; rfl
  · rw [hn]; simp [data0, rosterOf, pkOf_len, flat_len, key1, key2]
  · rw [hn, data0, keys_rosterOf (flat_len _) key1_len key2_len]
    exact nodup3 (flat_ne 255 (by norm_num) _) (flat_ne 255 (by norm_num) _) keys_ne
  · rcases j with ⟨_ | _ | _ | n, hj⟩
    · rw [if_pos (mem_small_C.2 (by norm_num))]
      intro i
      show keyAt data0 0 ≠ pkOf i
      rw [data0, keyAt_rosterOf_zero (flat_len _)]
      exact flat_ne 255 (by norm_num) i
    · rw [if_neg (by rw [mem_small_C]; norm_num)]
      show keyAt data0 1 = pkOf _
      rw [data0, keyAt_rosterOf_one (flat_len _) key1_len]
      rfl
    · rw [if_neg (by rw [mem_small_C]; norm_num)]
      show keyAt data0 2 = pkOf _
      rw [data0, keyAt_rosterOf_two (flat_len _) key1_len key2_len]
      rfl
    · exfalso; simp only [small] at hj; omega

theorem takes : Takes := by
  refine ⟨small 1, plainKit, fairTab plainKit, pkOf, s0,
    (({ w0 with committees := [(0, data0, rosterHash plainKit (fairTab plainKit) data0)] }, s0.1.2), s0.2), data0,
    plain_ok, fair_tab _, reached_s0, read_data0, ?_, rfl, ⟨rosterOf (flat 254) key1 key2 (List.replicate 96 0), ?_, ?_, _,
      List.mem_singleton_self _, rfl⟩, ⟨rosterOf (pkOf (seat3 0 (by norm_num))) key1 key2 (List.replicate 96 0), ?_, ?_⟩⟩
  · refine (answers_roster _ _ _ _ _ _ _).2 ?_
    have hok : RosterOk plainKit s0.1.1 0 data0 (rosterHash plainKit (fairTab plainKit) data0) := ok_data0 _
    simp only [rosterStep, if_pos hok]
    rfl
  · exact read_rosterOf (flat_len _) key1_len key2_len List.length_replicate
      (nodup3 (flat_ne 254 (by norm_num) _) (flat_ne 254 (by norm_num) _) keys_ne)
  · intro h
    have := congrArg (keyAt · 0) h
    simp only [data0, keyAt_rosterOf_zero (flat_len _)] at this
    exact absurd (flat_inj this) (by decide)
  · exact read_rosterOf (pkOf_len _) key1_len key2_len List.length_replicate
      (nodup3 (pkOf_ne (seat3_ne (by norm_num))) (pkOf_ne (seat3_ne (by norm_num))) keys_ne)
  · refine ⟨seat3 0 (by norm_num), mem_inter.2 ⟨by rw [small_on_zero]; exact mem_univ _, mem_small_C.2 (by simp [seat3])⟩,
      seat3 0 (by norm_num), ?_⟩
    show keyAt _ 0 = pkOf _
    exact keyAt_rosterOf_zero (pkOf_len _)
end MoulinMajority.ByteMove.Wit
