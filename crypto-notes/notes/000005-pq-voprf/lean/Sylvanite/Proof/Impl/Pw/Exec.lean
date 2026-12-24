import Sylvanite.Spec.Code.Pw.Exec
import Sylvanite.Proof.Impl.Pw.Defs
import Sylvanite.Proof.Math.Oracle.Basic
/-! Running parties against a host. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
variable {η K St SK α β : Type}

section
variable (a : ∀ q : Call K St SK, η → q.Ans × η)
@[simp] theorem exec_bind (c : Hon K St SK α) (f : α → Hon K St SK β) (h : η) :
    exec a (c >>= f) h = (exec a c h).bind fun o => exec a (f o.1) o.2 := by
  induction c generalizing h with
  | pure x => rfl
  | query q k ih => exact ih _ _
  | sample p k ih => rfl
@[simp] theorem exec_map (f : α → β) (c : Hon K St SK α) (h : η) :
    exec a (f <$> c) h = (exec a c h).map (Prod.map f id) := by
  rw [Comp.map_def, exec_bind]; cases exec a c h <;> rfl
/-- A party's bind: an error ends it. -/
@[simp] theorem exec_run_bind (c : Party K St SK α) (f : α → Party K St SK β) (h : η) :
    exec a (c >>= f).run h = (exec a c.run h).bind fun o =>
      match o.1 with | .ok x => exec a (f x).run o.2 | .error e => some (.error e, o.2) := by
  refine (exec_bind a c.run _ h).trans ?_
  congr 1; funext o; rcases o with ⟨_ | _, _⟩ <;> rfl
@[simp] theorem exec_run_map (f : α → β) (c : Party K St SK α) (h : η) :
    exec a (f <$> c).run h = (exec a c.run h).map (Prod.map (Except.map f) id) := by
  refine (exec_bind a c.run _ h).trans ?_
  rcases exec a c.run h with _ | ⟨_ | _, _⟩ <;> rfl
@[simp] theorem exec_elift (c : Hon K St SK α) (h : η) :
    exec a (ExceptT.lift c : Party K St SK α).run h = (exec a c h).map (Prod.map .ok id) := exec_map a _ c h
@[simp] theorem exec_check (e : Err) (p : Bool) (h : η) :
    exec a (check e p : Party K St SK Unit).run h = some (if p then .ok () else .error e, h) := by
  cases p <;> rfl
@[simp] theorem exec_need (e : Err) (o : Option α) (h : η) :
    exec a (need e o : Party K St SK α).run h = some (o.elim (.error e) .ok, h) := by
  cases o <;> rfl
/-- A list of steps that neither fail nor change the host. -/
theorem exec_mapM (f : α → Party K St SK β) (g : α → β) (l : List α) (h : η)
    (hf : ∀ x ∈ l, exec a (f x).run h = some (.ok (g x), h)) :
    exec a (l.mapM f).run h = some (.ok (l.map g), h) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, exec_run_bind, hf x (by simp)]
    simp [ih fun y hy => hf y (by simp [hy])]
end

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {I : host.Host η K St SK} (H : HostSpec I)

def maskV (label : String) (fields : List Bytes) (data : Bytes) : Bytes :=
  xor data ((List.range ((data.length + 135) / 136)).map fun i => hashV 136 label (fields ++ [le64 i])).flatten
@[simp] theorem exec_hash (n l fs) (h : η) :
    exec H.ans (Pw.hash n l fs).run h = some (.ok (hashV n l fs), h) := by
  rw [Pw.hash, exec_run_map, exec_call, H.block]; rfl
@[simp] theorem exec_mask (l fs d) (h : η) :
    exec H.ans (Pw.mask l fs d).run h = some (.ok (maskV l fs d), h) := by
  rw [Pw.mask, exec_run_bind, exec_mapM _ _ (fun i => hashV 136 l (fs ++ [le64 i])) _ _ fun _ _ => exec_hash ..]
  rfl
theorem length_block_bytes (b : Block) : (Hash.bytes (List.ofFn b)).length = 136 := by
  simp [Hash.bytes, Fips202.bytesOfLane]
theorem length_hashV {n} (hn : n ≤ 136) (l fs) : (hashV n l fs).length = n := by
  rw [hashV, first, List.length_take, length_block_bytes]; omega
@[simp] theorem length_maskV (l fs d) : (maskV l fs d).length = d.length := by
  simp only [maskV, Pw.xor, List.length_zipWith, List.length_flatten, List.map_map, Function.comp_def,
    length_hashV le_rfl, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  omega

end Sylvanite.Impl.Pw
