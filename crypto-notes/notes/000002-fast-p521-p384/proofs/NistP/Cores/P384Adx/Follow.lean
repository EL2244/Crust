import NistP.Cores.Glue.Defs
import NistP.Cores.Glue.Find
import NistP.Arith.CertSound
import NistP.Word.NormSound
import NistP.Word.Table
import NistP.Spec.Params
/-!
# Sequences of calls of routines that compute polynomials
-/
namespace NistP.Cores.P384Adx
open Isa NistP.Word Isa.Word NistP.Arith NistP.Arith.Net NistP.Arith.Glue NistP.FPoly

abbrev Fp := ZMod params384.p

/-- A routine: the ranges and elements of its inputs and results, its number, and what it computes. -/
structure Routine where
  i : Side
  o : Side
  id : Nat
  chain : Chain

def Routine.stage (r : Routine) : Stage := ⟨r.i, r.o, .call r.id⟩

def Routine.Ok (F : Calls) (r : Routine) : Prop := Meets params384.p r.i r.o (F.fn r.id) fun a b => b = r.chain.eval a

def chains (rs : List Routine) : List (Option Chain) := rs.map (some ·.chain)

def Computes (rs : List Routine) (id : Nat) (a b : List Fp) : Prop := ∀ r, rs[id]? = some r → b = r.chain.eval a

theorem chains_computes (rs : List Routine) : Chains (chains rs) (Computes rs) := by
  intro id c hc a b h
  rw [chains, List.getD_eq_getElem?_getD, List.getElem?_map] at hc
  cases e : rs[id]? with
  | none => rw [e] at hc; cases hc
  | some r => rw [e] at hc; cases hc; exact h r e

theorem stages_meet {F : Calls} {rs : List Routine} (h : ∀ r ∈ rs, r.Ok F) (id : Nat) (g : Stage)
    (e : (rs.map Routine.stage)[id]? = some g) : Meets params384.p g.i g.o (g.src.fn F) (Computes rs id) := by
  rw [List.getElem?_map] at e
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 e
  exact fun x hx => ⟨(h r (List.mem_of_getElem? hr) x hx).1, fun r' hr' => by
    rw [hr] at hr'; cases hr'; exact (h r (List.mem_of_getElem? hr) x hx).2⟩

theorem ok_nil {F : Calls} : ∀ r ∈ ([] : List Routine), r.Ok F := fun _ h => nomatch h

theorem ok_cons {F : Calls} {r : Routine} {rs : List Routine} (h : r.Ok F) (t : ∀ r ∈ rs, r.Ok F) : ∀ s ∈ r :: rs, s.Ok F :=
  fun s hs => (List.mem_cons.1 hs).elim (· ▸ h) (t s)

theorem ok_of_refines {F : Calls} {i o id f P c} (e : Exact F id f) (h : Refines params384.p i o (f.eval F) P (Chain.eval c)) :
    Routine.Ok F ⟨i, o, id, c⟩ := fun x hx => by
  change o.InRange (F.fn id x) ∧ o.res _ (F.fn id x) = _
  rw [(e x).1]; exact (h x hx).2

theorem p_pos : 0 < params384.p := by decide +kernel

/-- The function that was extracted from the code is the sequence of calls `h`, once the small parts are put in. -/
theorem meets_of_same {F : Calls} {t : Table} {id f h i o R} (I : Implements F t) (e : t[id]? = some (some f))
    (s : sameFn (pickTable (· < 48) t 0) 1 f h = true) (m : Meets params384.p i o (Fn.eval F h) R) :
    Meets params384.p i o (F.fn id) R := fun x hx => by
  rw [(I id f e x).1, sameFn_sound (I.inlines _) s]; exact m x hx

theorem meets_of_flat {F : Calls} {t : Table} {id f p i o R} (I : Implements F t) (e : t[id]? = some (some f))
    (s : (flatten (pickTable p t 0) 1 f).isSome = true)
    (m : Meets params384.p i o (Fn.eval F ((flatten (pickTable p t 0) 1 f).getD default)) R) :
    Meets params384.p i o (F.fn id) R := fun x hx => by
  obtain ⟨h, eh⟩ := Option.isSome_iff_exists.1 s
  rw [eh] at m
  rw [(I id f e x).1, ← flatten_sound (I.inlines p) eh]; exact m x hx

theorem ok_of_closes {F : Calls} {rs : List Routine} {i o id c steps res d}
    (m : Meets params384.p i o (F.fn id) (Rel (withPick (Computes rs)) steps res))
    (h : (closes params384.p (chains rs) steps res c d && i.elems.length == c.nIn) = true) : Routine.Ok F ⟨i, o, id, c⟩ := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact m.mono fun a b ha _ r => closes_sound p_pos (chains_computes rs) h.1 (ha.trans h.2) r

/-- The steps follow the program `q` line by line. -/
def follows (rs : List Routine) (steps : List FStep) (res : List Net.Lin) (q : Slp) : Bool :=
  runs' (defsOf params384.p (chains rs) q.nIn steps) q ((List.range q.nIn).map .var) res

theorem follows_sound {rs steps res q} (h : follows rs steps res q = true) {a b : List Fp} (ha : a.length = q.nIn)
    (r : Rel (withPick (Computes rs)) steps res a b) : b = q.eval a := by
  obtain ⟨v, h1, h2, h3⟩ := r
  obtain ⟨_, h⟩ := Isa.foundOk_elim h
  have := runs_sound p_pos (defsOf_ok p_pos (chains_computes rs) q.nIn h2) h
  rw [h3, ← this, h1, ha]
  simp [List.map_map, Function.comp_def]

end NistP.Cores.P384Adx
