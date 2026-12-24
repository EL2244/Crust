import Sylvanite.Spec.Code.SumDefs
import Sylvanite.Proof.Impl.ProtoMain
import Sylvanite.Proof.Impl.Erase
/-! The words of a key determine its answers. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Sum
open Api Words

/-- The words of a value can be read off the front of a list. -/
private class Prefix (α : Type) [Words α] : Prop where
  inj : ∀ (a b : α) r r', words a ++ r = words b ++ r' → a = b ∧ r = r'

private theorem Prefix.map {α β} [Words α] [Words β] [Prefix β] (f : α → β) (hw : ∀ a, words a = words (f a))
    (hf : ∀ a b, f a = f b → a = b) : Prefix α :=
  ⟨fun a b r r' h => by rw [hw, hw] at h; exact (Prefix.inj _ _ _ _ h).imp_left (hf a b)⟩

private theorem Prefix.one {α} [Words α] (f : α → W) (hw : ∀ a, words a = [f a])
    (hf : ∀ a b, f a = f b → a = b) : Prefix α :=
  ⟨fun a b r r' h => by rw [hw, hw] at h; exact (List.cons.inj h).imp_left (hf a b)⟩

private theorem Prefix.eq {α} [Words α] [Prefix α] {a b : α} (h : words a = words b) : a = b :=
  (Prefix.inj a b [] [] (by rw [h])).1

private theorem widen_inj {n} (hn : n ≤ 64) {x y : BitVec n} (h : x.setWidth 64 = y.setWidth 64) : x = y := by
  have := congrArg (BitVec.setWidth n) h
  simpa [BitVec.setWidth_setWidth_of_le, hn] using this

private theorem bits_le : System.Platform.numBits ≤ 64 := by
  rcases System.Platform.numBits_eq with h | h <;> omega

private instance : Prefix U8 := .one _ (fun _ => rfl) fun ⟨_⟩ ⟨_⟩ h => congrArg _ (widen_inj (by decide) h)
private instance : Prefix U32 := .one _ (fun _ => rfl) fun ⟨_⟩ ⟨_⟩ h => congrArg _ (widen_inj (by decide) h)
private instance : Prefix U64 := .one _ (fun _ => rfl) fun ⟨_⟩ ⟨_⟩ h => congrArg _ h
private instance : Prefix Usize := .one _ (fun _ => rfl) fun ⟨_⟩ ⟨_⟩ h => congrArg _ (widen_inj bits_le h)
private instance : Prefix I32 := .one _ (fun _ => rfl) fun ⟨_⟩ ⟨_⟩ h => congrArg _ (widen_inj (by decide) h)
private instance : Prefix I64 := .one _ (fun _ => rfl) fun ⟨_⟩ ⟨_⟩ h => congrArg _ h
private instance : Prefix Bool := .one _ (fun _ => rfl) (by decide)

private theorem halves_inj {x y : BitVec 128} (h : x.setWidth 64 = y.setWidth 64)
    (h' : (x >>> 64).setWidth 64 = (y >>> 64).setWidth 64) : x = y := by
  have a := congrArg BitVec.toNat h
  have b := congrArg BitVec.toNat h'
  have := x.isLt
  have := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at a b
  exact BitVec.eq_of_toNat_eq (by omega)

private instance : Prefix U128 := ⟨fun ⟨_⟩ ⟨_⟩ _ _ h =>
  have ⟨a, h⟩ := List.cons.inj h
  have ⟨b, h⟩ := List.cons.inj h
  ⟨congrArg _ (halves_inj a b), h⟩⟩

private instance {α β} [Words α] [Words β] [Prefix α] [Prefix β] : Prefix (α × β) := ⟨fun a b r r' h => by
  have h : words a.1 ++ words a.2 ++ r = words b.1 ++ words b.2 ++ r' := h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨e, h⟩ := Prefix.inj _ _ _ _ h
  obtain ⟨e', h⟩ := Prefix.inj _ _ _ _ h
  exact ⟨Prod.ext e e', h⟩⟩

private theorem flat {α} [Words α] [Prefix α] : ∀ (l l' : List α), l.length = l'.length → ∀ r r',
    l.flatMap words ++ r = l'.flatMap words ++ r' → l = l' ∧ r = r'
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | a :: l, b :: l', e, r, r', h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨e1, h1⟩ := Prefix.inj _ _ _ _ h
    exact (flat l l' (Nat.succ.inj e) _ _ h1).imp_left (congrArg₂ _ e1)

private instance {α} [Words α] [Prefix α] : Prefix (alloc.vec.Vec α) := ⟨fun a b r r' h => by
  obtain ⟨e, h⟩ : BitVec.ofNat 64 a.val.length = .ofNat 64 b.val.length ∧ _ := List.cons.inj h
  have la : a.val.length < 2 ^ 64 := by
    have := a.property; have := Usize.cMax_bound; have := Usize.bounds_eq; scalar_tac
  have lb : b.val.length < 2 ^ 64 := by
    have := b.property; have := Usize.cMax_bound; have := Usize.bounds_eq; scalar_tac
  have e := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb] at e
  exact (flat _ _ e _ _ h).imp_left (alloc.vec.Vec.ext _ _)⟩

private instance {α n} [Words α] [Prefix α] : Prefix (Array α n) := ⟨fun a b _ _ h =>
  (flat _ _ (a.property.trans b.property.symm) _ _ (List.cons.inj h).2).imp_left (Aeneas.Std.Array.ext _ _)⟩

private instance : Prefix params.Ladder := .map (fun x => (x.len, x.steps)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix params.ClientNizk := .map (fun x => (x.log_d, x.k, x.rows, x.mu, x.ell, x.eta,
    x.grind)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix params.Group := .map (fun x => (x.first, x.count, x.f2, x.fb, x.spectral, x.nb, x.bd))
    (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix params.PkNizk := ⟨fun a b r r' h => by
  have h : words (a.log_d, a.k, a.rows, a.ell, a.eta, a.rho, a.grind, a.jg, a.tg2, a.zbg, a.lad_g) ++ _ ++ r =
    words (b.log_d, b.k, b.rows, b.ell, b.eta, b.rho, b.grind, b.jg, b.tg2, b.zbg, b.lad_g) ++ _ ++ r' := h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨e, h1⟩ := Prefix.inj _ _ _ _ h
  refine (flat _ _ (a.groups.property.trans b.groups.property.symm) _ _ h1).imp_left fun g => ?_
  replace g := Aeneas.Std.Array.ext _ _ g
  clear h h1; cases a; cases b; dsimp only at e g; cases e; cases g; rfl⟩
private instance : Prefix params.Suite := .map (fun x => (x.id, x.mode, x.deg, x.n, x.d, x.s, x.m, x.tau, x.cts,
    x.slots, x.n_main, x.reps, x.fold, x.q, x.qb, x.prim, x.e, x.beta, x.pd, x.t, x.du, x.dv, x.weight, x.j1,
    x.j2, x.t1_sq, x.t2_sq, x.zb1, x.zb2, x.b_sq, x.w_sq, x.lc_sq, x.fh_sq, x.lad_r, x.lad_w, x.lad_y1,
    x.lad_y2, x.lad_beta, x.kappa_beta, x.client, x.pk)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix zq.Tw := .map (fun x => (x.a, x.b)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix zq.Zq := .map (fun x => (x.q, x.bits, x.small, x.c, x.qi, x.mu, x.t24, x.t32, x.t58,
    x.t64)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix ntt.Ntt := .map (fun x => (x.logn, x.f, x.i, x.ninv)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix ring.Ring := .map (fun x => (x.zq, x.ntt, x.n)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance {L} : Prefix (fp.Fp L) := .map (fun x => x.v) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance {L} : Prefix (fp.FpCtx L) := .map (fun x => (x.p, x.ninv, x.one, x.c64, x.r, x.pm2, x.nwords,
    x.nbytes)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance {L} : Prefix (slot.Slots L) := .map (fun x => (x.t, x.lo, x.hi, x.off, x.tq, x.ninv)) (fun _ =>
    rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix nizk_decs.Decs := .map (fun x => (x.suite, x.sys, x.psi, x.logn, x.lc, x.d1, x.nopen,
    x.nr, x.eta, x.ell, x.grind)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix ext.Ext := .map (fun x => (x.e, x.tb)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix nizk_proj.Seg := .map (fun x => (x.off, x.len, x.weight)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix nizk_proj.Proj := .map (fun x => (x.rows, x.cols, x.zb, x.zsq, x.segs)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix nizk_stmt.Shape := .map (fun x => (x.deg, x.copies, x.n, x.m, x.nb, x.nx)) (fun _ =>
    rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix nizk_a.ParamsA := .map (fun x => (x.decs, x.k, x.m, x.mu, x.e, x.beta, x.ext, x.nw,
    x.ne, x.p1, x.p2, x.shape)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix params_ctx.Ctx := .map (fun x => (x.s, x.rg, x.fc, x.sl, x.th, x.tinv, x.pa, x.g)) (fun _
    => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix server.EvalKey := .map (fun x => (x.kid, x.k)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private instance : Prefix api.Evaluator := .map (fun x => (x.cx, x.ek)) (fun _ => rfl)
  (by rintro ⟨⟩ ⟨⟩ h; dsimp only at h; cases h; rfl)
private theorem server_eq {a b : api.Server} {r r'} (h : words a ++ r = words b ++ r') :
    b = { a with key := { a.key with key := { a.key.key with a := b.key.key.a, body := b.key.key.body } } } ∧ r = r' := by
  obtain ⟨e, h1⟩ := Prefix.inj (a.cx, a.key.key.kid, a.key.key.mx, a.key.st, a.key.ek, a.second, a.sk, a.check)
    (b.cx, b.key.key.kid, b.key.key.mx, b.key.st, b.key.ek, b.second, b.sk, b.check) _ _ h
  obtain ⟨_, ⟨⟨_, _, _, _⟩, _, _⟩, _, _, _⟩ := a
  obtain ⟨_, ⟨⟨_, _, _, _⟩, _, _⟩, _, _, _⟩ := b
  dsimp only at e; cases e; exact ⟨rfl, h1⟩

private theorem unread (s : api.Server) (a body) :
    ServerAlike s { s with key := { s.key with key := { s.key.key with a, body } } } := by
  refine ⟨funext fun req => funext fun info => ?_, rfl, ?_⟩
  · simp only [api.Server.blind_evaluate, api.Server.damaged, api.Server.again, api.Server.conclude,
      server.blind_evaluate, server.verify_request, sylvanite_ct.hide_ref, bind_tc_ok]
  · simp only [api.Server.public_key, api.Server.releases, api.Server.owns, api.Server.key_ref]

theorem server_complete : ∀ a b : api.Server, words a = words b → ServerAlike a b := fun a b h => by
  rw [(server_eq (a := a) (b := b) (r := []) (r' := []) (by rw [h])).1]; exact unread ..

theorem evaluator_complete : ∀ a b : api.Evaluator, words a = words b → a = b := fun _ _ => Prefix.eq

/-! ### Examples -/

private theorem OneWord.left {α β} [Words α] [Words β] {a a' : α} (b : β) (h : OneWord a a') :
    OneWord (a, b) (a', b) := by
  obtain ⟨p, x, y, q, h1, h2, n⟩ := h
  exact ⟨p, x, y, q ++ words b, by show words a ++ _ = _; simp [h1], by show words a' ++ _ = _; simp [h2], n⟩

private theorem OneWord.right {α β} [Words α] [Words β] (a : α) {b b' : β} (h : OneWord b b') :
    OneWord (a, b) (a, b') := by
  obtain ⟨p, x, y, q, h1, h2, n⟩ := h
  exact ⟨words a ++ p, x, y, q, by show _ ++ words b = _; simp [h1], by show _ ++ words b' = _; simp [h2], n⟩

private theorem OneWord.set {α} [Words α] {l : List α} {i a a'} (e : l[i]? = some a) (h : OneWord a a') :
    OneWord l (l.set i a') := by
  obtain ⟨p, x, y, q, h1, h2, n⟩ := h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
  refine ⟨.ofNat 64 l.length :: (l.take i).flatMap words ++ p, x, y, q ++ (l.drop (i + 1)).flatMap words, ?_, ?_, n⟩
  · show _ :: List.flatMap _ _ = _
    have : l.flatMap words = (l.take i ++ l[i] :: l.drop (i + 1)).flatMap words := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    rw [this, List.flatMap_append, List.flatMap_cons, h1]; simp only [List.cons_append, List.append_assoc]
  · show _ :: List.flatMap _ _ = _
    rw [List.length_set, List.set_eq_take_append_cons_drop, if_pos hi]
    simp [h2]

private theorem vec_set {α} (v : alloc.vec.Vec α) (i x) : ∃ w : alloc.vec.Vec α, w.val = v.val.set i x :=
  ⟨.from (v.val.set i x) (by rw [List.length_set]; exact v.property), alloc.vec.Vec.from_val ..⟩

private theorem arr_set {α n} (v : Array α n) (i x) : ∃ w : Array α n, w.val = v.val.set i x :=
  ⟨.from (v.val.set i x) (by rw [List.length_set]; exact v.property), Array.from_val ..⟩

private theorem map_set {α β} (f : α → β) (g : β → β) {l : List α} {i a a'} (e : l[i]? = some a) (h : f a' = g (f a)) :
    (l.set i a').map f = (l.map f).modify i g := by
  rw [List.map_set, h, List.modify_eq_set_getElem?, List.getElem?_map, e]; rfl

theorem examples : Examples := by
  intro s
  refine ⟨fun i j k x r e y hr he hy n => ?_, fun i k x e y he hy n => ?_⟩
  · obtain ⟨e', h1⟩ := vec_set e k x
    obtain ⟨r', h2⟩ := vec_set r j e'
    obtain ⟨m, h3⟩ := vec_set s.key.key.mx i r'
    have o0 : OneWord y x := ⟨[], _, _, [], rfl, rfl, fun c => n (U64.bv_eq_imp_eq _ _ c.symm)⟩
    have o1 : OneWord e e' := show OneWord e.val e'.val from h1 ▸ .set hy o0
    have o2 : OneWord r r' := show OneWord r.val r'.val from h2 ▸ .set he o1
    have o3 : OneWord s.key.key.mx m := show OneWord s.key.key.mx.val m.val from h3 ▸ .set hr o2
    refine ⟨m, OneWord.right s.cx (.right s.key.key.kid (.left (s.key.st, s.key.ek, s.second, s.sk, s.check) o3)), ?_⟩
    rw [h3]; refine map_set _ _ hr ?_
    rw [h2]; exact map_set _ _ he h1
  · obtain ⟨v, h1⟩ := arr_set e.v k x
    obtain ⟨m, h2⟩ := vec_set s.cx.sl.lo i ⟨v⟩
    have o0 : OneWord y x := ⟨[], _, _, [], rfl, rfl, fun c => n (Prefix.eq (congrArg (· :: []) c.symm))⟩
    have o1 : OneWord e ⟨v⟩ := show OneWord e.v.val v.val from h1 ▸ .set hy o0
    have o2 : OneWord s.cx.sl.lo m := show OneWord s.cx.sl.lo.val m.val from h2 ▸ .set he o1
    have o3 : OneWord s.cx.sl { s.cx.sl with lo := m } :=
      OneWord.right s.cx.sl.t (.left (s.cx.sl.hi, s.cx.sl.off, s.cx.sl.tq, s.cx.sl.ninv) o2)
    have o4 : OneWord s.cx { s.cx with sl := { s.cx.sl with lo := m } } :=
      OneWord.right s.cx.s (.right s.cx.rg (.right s.cx.fc (.left (s.cx.th, s.cx.tinv, s.cx.pa, s.cx.g) o3)))
    refine ⟨m, OneWord.left (s.key.key.kid, s.key.key.mx, s.key.st, s.key.ek, s.second, s.sk, s.check) o4, ?_⟩
    rw [h2]; exact map_set _ _ he h1

end Sylvanite.Impl.Sum
