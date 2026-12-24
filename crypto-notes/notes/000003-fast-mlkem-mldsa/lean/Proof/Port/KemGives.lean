import Proof.Port.KemJobs
import Proof.Port.FlatSound
import Proof.Port.Text
import Proof.Kem.Join
/-! # From the claims on the portable routines to their contracts -/
namespace PQ.Kem.Portable
open Isa Lanes Math.Kem
open Spec.Kem hiding piece
open Math.Dsa hiding at_poly poly_ext
open Spec.Keccak (little)

theorem premise {J : Job} {g x} (ok : J.ins.all (In.ok T) = true) (o : ordered (claim J).free (claim J).lines = true)
    (h : T.Given J.ins g (cut (J.ins.map (In.size T)) x)) :
    ∃ ν, (claim J).Pre ν x ∧ Def 3329 (claim J).small ν (claim J).free (claim J).lines ∧
      Env ν (varAt J.ins) J.ins g (cut (J.ins.map (In.size T)) x) := by
  generalize hi : cut (J.ins.map (In.size T)) x = i at h
  obtain ⟨ν, a, d, d'⟩ := (claim J).values o (values g i J.ins 0)
  have V := fun j b e t ht => (fun (k : _ ∧ _) => (a _ k.1).trans k.2) (values_at g i J.ins 0 j b e t ht)
  simp only [Nat.zero_add] at V
  have S : ∀ j s, J.ins[j]? = some (.form s) → St ν (varAt J.ins j) (g j) := fun j s e =>
    ⟨(h j s e).1, fun t ht => by rw [V j _ e t ht]; exact z_val _⟩
  have H : ∀ j s, J.ins[j]? = some (.form s) → ∀ l < (T.form s).words,
      signed (T.form s).width i[j]! l = (piece (start (J.ins.map (In.size T)) j) (T.form s).width l true).of x := fun j s e l hl => by
    have ob := List.all_eq_true.1 ok _ (List.mem_of_getElem? e)
    simp only [In.ok, Form.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ob
    rw [← hi, string_at e]; exact signed_eq _ _ _ _ _ ob.1.2 (Form.inside ob.1.1 hl)
  refine ⟨ν, ⟨d, in_range _ 0 ok fun j s e l hl => ?_, fun p hp => ?_, fun _ hw => nomatch hw⟩, d', fun j f => ?_, fun j n b t ht => ?_⟩
  · rw [Nat.zero_add, ← H j s e l hl]; exact ⟨((h j s e).2 l hl).1, ((h j s e).2 l hl).2.1⟩
  · obtain ⟨⟨b, j⟩, m, hp⟩ := List.mem_flatMap.1 hp
    have e : J.ins[j]? = some b := List.mem_zipIdx_iff_getElem?.1 m
    have ob := List.all_eq_true.1 ok b (List.mem_of_getElem? e)
    cases b with
    | form s =>
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
      have hl := List.mem_range.1 hl
      simp only [In.ok, Form.ok, Bool.and_eq_true, List.all_eq_true (l := List.range _), List.mem_range] at ob
      have a1 := sum_moved (S j s e) _ (ob.2 l hl)
      have a2 := ((h j s e).2 l hl).2.2
      rw [H j s e l hl] at a2
      show ((3329 : Nat) : Int) ∣ _
      simp only [Spec.Kem.q] at a2; dsimp only; omega
    | bits n =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      have ht := List.mem_range.1 ht
      show Field.of _ _ = ν _
      rw [V j _ e t ht, piece_of x _ n 1 t (by omega) (by omega), ← hi, string_at e]; rfl
    | skip n => exact nomatch hp
  · unfold formIn at f; split at f
    · exact S j _ ‹_›
    · cases f
  · exact V j (.bits n) (by simpa [bitsIn] using b) t ht

def early (ls : List Line) : Bool := ls.all fun | .fn g _ => Nat.blt g 24 | _ => true

theorem def_early {ν base ls more} (e : early ls = true) (h : Def 3329 (small T ++ more) ν base ls) : Df T ν base ls := fun i l hl => by
  rw [h i l hl]
  have := List.all_eq_true.1 e l (List.mem_of_getElem? hl)
  cases l <;> try rfl
  simp only [Nat.blt_eq] at this
  simp only [Line.eval, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa [small] using this)]

theorem pack_plain : ∀ d ∈ [1, 4, 5, 10, 11], ∀ x < 3329, Small.eval (packer 0 d 0) [(x : Nat)] = compress d (Fin.ofNat q x) := by
  have : ∀ d ∈ [1, 4, 5, 10, 11], ∀ a < 53, ∀ b < 64, packs 0 d (64 * a + b) = true := by decide +kernel
  intro d hd x hx
  have := this d hd (x / 64) (by omega) (x % 64) (by omega)
  rw [Nat.div_add_mod] at this
  have := eq_of_beq this
  rwa [show (2 : Int) ^ 0 * (x : Int) % 3329 = x by omega] at this

def ok (J : Job) : Bool := J.ok T && ordered (claim J).free (claim J).lines && early (J.out.expr.lines T (varAt J.ins) (J.claim T).free).1

theorem squeezes {ps ins c e s} (ok : ok ⟨ps, ins, .squeeze c e⟩ = true) :
    (claim ⟨ps, ins, .squeeze c e⟩).Yields (Job.meaning ⟨ps, ins, .squeeze c e⟩ T s) := by
  generalize hJ : (⟨ps, ins, .squeeze c e⟩ : Job) = J at *
  have ho : J.out = .squeeze c e := hJ ▸ rfl
  simp only [Portable.ok, Job.ok, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, o1⟩, o2⟩, o3⟩, -⟩, o4⟩, o5⟩ := ok
  intro x
  obtain ⟨more, e2⟩ := List.isPrefixOf_iff_prefix.1 e2
  rw [show (J.meaning T s).sig.inSizes = _ from e1, show (J.meaning T s).sig.outSizes = _ from e2.symm]
  refine fun ⟨g, h⟩ => ⟨let ⟨ν, p, _⟩ := premise o1 o4 h; ⟨ν, p⟩, fun y k g h => ?_⟩
  obtain ⟨ν, p, d, E⟩ := premise o1 o4 h
  have post := k ν p
  have st := lines_st E _ _ o3 (def_early o5 (Def.left d))
  have d2 := Def.right d rfl
  simp only [claim, Job.claim, Claim.Post, ho, Out.ending] at post d2 d st o2
  show Out.Is T g _ _ J.out
  rw [ho]
  generalize cut (J.ins.map (In.size T)) x = i at *
  have hc : c ∈ [1, 4, 5, 10, 11] := by simpa [Out.ok] using o2
  refine encoded (by rw [List.length_map]; exact st.1) (fun v hv => ?_) (fun t ht => ?_) post
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hv; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · have l : t < (e.eval g i).length := st.1 ▸ ht
    have sm : (small T ++ (List.range 12).map fun d => packer 0 d 0).getD (24 + c) [] = packer 0 c 0 := by
      have : c < 12 := by simp at hc; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [small])]
      simp [small, this]
    rw [(Def.right d2 (length_block ..)).at ht, Line.eval, sm, List.map_cons, List.map_nil, (Def.left d2).at ht]
    have a := z_eq.1 (st.2 t ht)
    rw [packer_mod _ _ (b := (((e.eval g i)[t]!).val : Nat)) (by
      simp only [Line.eval, Lin.eval, sumTerms, Out.expr] at *; omega), pack_plain c hc _ (Fin.isLt _)]
    simp [l]

/-- The C function satisfies the contract. -/
def Does (f : String) (μ : Meaning) : Prop := ∀ X Λ, Steady (Port.wrapped Port.kemText) X Λ f μ.tight

theorem does {f J fs F} {fn : Fn} {C : Claim} (gives : C.Yields (J.meaning T 0)) (met : C.Met fn)
    (found : fs.map (fun e : String × NistP.Edge.Func => List.lookup e.1 (Port.wrapped Port.kemText).funcs) = fs.map (fun e => some e.2))
    (own : List.lookup f (Port.wrapped Port.kemText).funcs = some F)
    (flat : Port.runFlat Port.kemText.globs (jobs T 0 [J]).sig fs F = some (fn.body, fn.outs))
    (side : Port.sized (jobs T 0 [J]).sig fn.nIn = true) (wf : wfBody fn.nIn fn.body = true) : Does f (jobs T 0 [J]) := fun _ _ =>
  Port.steady_of_flat Port.kemText.globs_eq found own flat side wf fun x _ J' hJ g h => by
    cases List.mem_singleton.1 hJ
    exact (gives x ⟨g, h⟩).2 _ (fun ν p => (met _ ν x p).2) g h

theorem selects {f n fs F} {fn : Fn} (gives : (selectClaim n).Yields (select T n 0)) (met : (selectClaim n).Met fn)
    (found : fs.map (fun e : String × NistP.Edge.Func => List.lookup e.1 (Port.wrapped Port.kemText).funcs) = fs.map (fun e => some e.2))
    (own : List.lookup f (Port.wrapped Port.kemText).funcs = some F)
    (flat : Port.runFlat Port.kemText.globs (select T n 0).sig fs F = some (fn.body, fn.outs))
    (side : Port.sized (select T n 0).sig fn.nIn = true) (wf : wfBody fn.nIn fn.body = true) : Does f (select T n 0) := fun _ _ =>
  Port.steady_of_flat Port.kemText.globs_eq found own flat side wf fun x p => (gives x p).2 _ fun ν p => (met _ ν x p).2

end PQ.Kem.Portable
