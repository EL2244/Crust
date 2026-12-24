import Sylvanite.Spec.Traced.PasswordsPorter
import Sylvanite.Proof.Leak.PasswordsReady
import Sylvanite.Gen.Pw.Porter
/-! The web server's machine (code/pw/src/porter.rs). Passwords, data keys and the decoy secret are secret. The store sees
names and records, so these are public from the call of the store on. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
declass 32 porter.begin porter.renew porter.resume porter.local

open Classical in
noncomputable def Files.put (s : Slice U8 → Option Bytes) (a : Slice U8) (o : Option Bytes) (x : Slice U8) :
    Res Unit × (Slice U8 → Option Bytes) :=
  if s a = o then (.Ok (), Function.update s a (some ⟨x⟩)) else (.Err .Conflict, s)

noncomputable def Files.memory : Files where
  Self := Slice U8 → Option Bytes
  inst := ⟨fun s a => .ok (.Ok (s a), s), fun s a o x => .ok (put s a o x)⟩
  d := (fun _ a => Prim.sylvanite_ct.public_slice a,
    fun _ a _ x => Prim.sylvanite_ct.public_slice a ++ Prim.sylvanite_ct.public_slice x, ())
  sd := (fun s _ => (Sim.public_slice .U8).bind fun a => .prim (.ok (.Ok (s a), s)) [],
    fun s _ o _ => (Sim.public_slice .U8).bind fun a => (Sim.public_slice .U8).bind fun x => .prim (.ok (put s a o x)) [], ())
  get s _ a _ e _ := by
    subst e
    have := F.public_slice (x := a) (u := fun _ => []) (k := fun _ => .ok (core.result.Result.Ok (E := fail.Error) (s a), s))
      (k' := fun w => .prim (.ok (.Ok (s w), s)) []) (S := Eq) (same _)
    simpa [Tr.seq, sylvanite_ct.public_slice, Tr.after] using this
  swap s _ a _ o _ x _ e _ e' _ := by
    subst e e'
    have h := F.public_slice (x := x) (u := fun _ => []) (k := fun _ => .ok (put s a o x))
      (k' := fun w => .prim (.ok (put s a o w)) []) (S := Eq) (same _)
    have := F.public_slice (x := a) (k := fun _ => _) (u := fun _ => _)
      (k' := fun a => (Sim.public_slice .U8).bind fun x => .prim (.ok (put s a o x)) []) (S := Eq) h
    simpa [Tr.seq, sylvanite_ct.public_slice, Tr.after] using this
  marks _ _ _ _ := by simp [pubs, Prim.sylvanite_ct.public_slice, Word.word]

sim_theorem porter_begin : ∀ (p : Host) (g : Ledger) (r : Files), Simulates (X := p.Self × harden.Web p.Key × limit.Limit g.Self × r.Self × porter.Visit)
  (fun (h, w, l, s, v) => (web p w, l, s, caller v))
  (fun (h, w, l, s, v) => porter.begin p.inst g.inst r.inst h w l s v)
  (fun (h, w, l, s, v) => Of.sylvanite_pw.porter.begin.tr Of.shake.tr p.inst p.d g.inst g.d r.inst r.d h w l s v)
  (fun (h, w, l, s, v) => Of.sylvanite_pw.porter.begin.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd g.inst g.d g.sd r.inst r.d r.sd h w l s v)
sim_theorem porter_renew : ∀ (p : Host) (g : Ledger), Simulates (X := p.Self × harden.Web p.Key × limit.Limit g.Self × porter.Renewal)
  (fun (h, w, l, n) => (web p w, l, renewal n))
  (fun (h, w, l, n) => porter.renew p.inst g.inst h w l n)
  (fun (h, w, l, n) => Of.sylvanite_pw.porter.renew.tr Of.shake.tr p.inst p.d g.inst g.d h w l n)
  (fun (h, w, l, n) => Of.sylvanite_pw.porter.renew.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd g.inst g.d g.sd h w l n)
sim_theorem porter_resume : ∀ (p : Host) (g : Ledger) (r : Files), Simulates (X := p.Self × limit.Limit g.Self × r.Self × porter.Errand p.State × Res Bytes)
  (fun (h, l, s, e, a) => (l, s, chore p e, a))
  (fun (h, l, s, e, a) => porter.resume p.inst g.inst r.inst h l s e a)
  (fun (h, l, s, e, a) => Of.sylvanite_pw.porter.resume.tr Of.shake.tr p.inst p.d g.inst g.d r.inst r.d h l s e a)
  (fun (h, l, s, e, a) => Of.sylvanite_pw.porter.resume.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd g.inst g.d g.sd r.inst r.d r.sd h l s e a)
sim_theorem porter_local : ∀ (p : Host) (k : Drawer), Simulates (X := p.Self × k.Self)
  (fun (h, c) => (c.1, c.2.map lenV))
  (fun (h, c) => porter.local p.inst k.inst h c)
  (fun (h, c) => Of.sylvanite_pw.porter.local.tr p.inst p.d k.inst k.d h c)
  (fun (h, c) => Of.sylvanite_pw.porter.local.sim p.inst p.d p.sd k.inst k.d k.sd h c)

end Sylvanite.Leak.Pw
