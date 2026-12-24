import Model.SR.BxK
namespace E2E.SR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {α β : Type} {x : SB K} {z : RW K} {σ : Sh K} {D : α → SB K → Prop}

theorem Tri.loc {T : BP K α} (hT : AllQ Plain T) (hs : Same x z) (so : Sound x) :
    Tri c D T (loc c.cd c.nk c.cm σ T) x z fun a y b z' => b = a ∧ Both x z y z' ∧ z'.known = z.known ∧
      NewP x y fun k => hid k.2 = false ∧ ∀ i j th w, k.2 ≠ .vtag i j th w := tri_loc' hT hs so
theorem Tri.dry {T : BP K α} (hT : AllQ Plain T) (hd : AllQ Dry T) (hs : Same x z) (so : Sound x) :
    Tri c D T (SR.loc c.cd c.nk c.cm σ T) x z fun a y b z' => b = a ∧ Both x z y z' ∧ z'.known = z.known ∧ y.1.priv = x.1.priv :=
  ((Tri.loc hT hs so).post (Post.dry hd)).mono (fun _ _ _ _ q => ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.2⟩) fun _ _ q => q
theorem Tri.ro {D : Big → SB K → Prop} (q : Call K) (hs : Same x z) (so : Sound x)
    (hk : ∀ k ∈ z.used, (look x.1.opened k.1).isSome → k ∈ z.known) :
    Tri c D (getBig (.ro q)) (SR.loc c.cd c.nk c.cm σ (getBig (.ro q))) x z fun a y b z' => b = a ∧ Both x z y z' ∧
      NewP x y fun k => (look x.1.opened k.1).isSome ∧ k.1.opens = k.2.kind ∧ k.1.opens ≠ none := tri_ro q hs so hk
theorem Tri.ghost {T : BP K α} (hT : AllQ (fun q => ∃ h k, q = .eval h k ∧ hid k = true) T) (hs : Same x z) (so : Sound x) :
    Tri c D T (.ret ()) x z fun _ y _ z' => Both x z y z' ∧ z'.x = z.x ∧ z'.known = z.known ∧ y.1.names = x.1.names := tri_ghost hT hs so
theorem Tri.fetch {D : Strm → SB K → Prop} {R : Par} {i : Id} {rid : Y} {pk : Id → Nat} {rk : List (Id × Nat)} (hs : Same x z) (so : Sound x) :
    Tri c D (fetch R i rid pk rk) (.ret ()) x z fun kn y _ z' => Both x z y z' ∧ z'.x = z.x ∧ z'.known = z.known ∧
      y.1.names = x.1.names ∧ Fetched y.1 rid (fcalls R i pk rk) kn ∧ NewP x y fun k => NoTag k.2 := tri_fetch hs so
theorem Tri.mkTags {D : List (Id × Bytes) → SB K → Prop} {P : RProc K} {th : Y} {tl : List (Tn × Id)} {v : Vec} (hs : Same x z) (so : Sound x) :
    Tri c D (mkTags P.pk P.i th (tl.map fun e => (e.1, e.2, tval (P.at c.U).f e.1 v e.2))) (.ret ()) x z fun tg y _ z' =>
      Both x z y z' ∧ z'.x = z.x ∧ z'.known = z.known ∧ y.1.names = x.1.names ∧ TagsOf c.U y.1 P th tl v tg ∧
      NewP x y fun k => ∃ e ∈ tl, k = (y.1.name (P.pk e.2), .echo e.1 P.i e.2 th (tval (P.at c.U).f e.1 v e.2)) := tri_mkTags hs so
theorem tagsFor_eq (U : Setup) (P : RProc K) (th : Y) (nm : Tn) (v : Vec) (y : Id → Vec) (h : ∀ j, y j = tval (P.at U).f nm v j) :
    tagsFor U P th nm y = RO.mkTags P.pk P.i th ((toG U P nm).map fun e => (e.1, e.2, tval (P.at U).f e.1 v e.2)) := by
  unfold tagsFor toG; simp only [List.map_map, h]; rfl
theorem Tri.newOm {D : Om → SB K → Prop} {P : RProc K} {rid th : Y} {r : Nat} {wd : Word} (hs : Same x z) (so : Sound x)
    (hv : P.sv < x.1.names.length) (hn : isVal (x.1.name P.sv) = false) (hd : ∀ d ∈ P.seeds, isVal (x.1.name d) = false) :
    Tri c D (newOm P rid th r wd) (SR.loc c.cd c.nk c.cm σ (newSeed (eraseP P) th r)) x z fun ω y sd z' => Both x z y z' ∧
      z'.known = z.known ∧ Drawn y.1 P rid th r wd sd ω ∧ NewP x y fun k => NoTag k.2 := tri_newOm hs so hv hn hd
theorem Tri.sTagsR {P Pe : RProc K} {th : Y} {tl : List (Tn × Id)} {v : Vec} {tg : List (Id × Bytes)} (hs : Same x z)
    (e : Pe.pk = P.pk ∧ Pe.i = P.i ∧ Pe.hd = P.hd) (h : TagsOf c.U x.1 P th tl v tg) :
    Tri c No (.ret ()) (sTags c.U Pe th tl v) x z fun _ y u z' => y = x ∧ z' = z ∧
      u = (tg, tl.map fun e => (x.1.name (P.pk e.2), .echo e.1 P.i e.2 th (tval (P.at c.U).f e.1 v e.2))) := tri_sTagsR hs e h
theorem Tri.readS {rid : Y} {l : List (Nat × Lab × Id × Id)} (hs : Same x z)
    (h : ∀ e ∈ l, ∀ m, let k := gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2)
      (valAt x.1 k.1 k.2).isSome ∧ (readable k = true ∨ (k ∈ z.used → k ∈ z.known))) :
    Tri c No (.ret ()) (readS z.x.1 rid l) x z fun _ y kn z' => y = x ∧ Fetched x.1 rid l kn ∧
      ∃ kl, z' = { z with known := kl ++ z.known } ∧ ∀ k ∈ kl, readable k = false ∧
        ∃ e ∈ l, ∃ m, k = gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2) := tri_readS hs h
theorem Tri.checks {D : (Id → Bool) → SB K → Prop} {pk : Id → Nat} {i : Id} {th : Y} {nm : Tn} {snd : List Id} {e : Id → Vec}
    {tags : Id → Bytes} (hs : Same x z) (so : Sound x) :
    Tri c D (checks pk i th nm snd e tags) (SR.loc c.cd c.nk c.cm σ (checks pk i th nm snd e tags)) x z fun ok y ok' z' =>
      ok' = ok ∧ Both x z y z' ∧ z'.known = z.known ∧ y.1.priv = x.1.priv ∧ y.1.names = x.1.names ∧ (∀ j, ok j = true → j ∈ snd ∧ j ≠ i) ∧
      ∀ j, ok j = true → isVal (x.1.name (pk j)) = false → (look x.1.priv (x.1.name (pk j), .echo nm j i th (e j))).isSome :=
  tri_checks hs so
theorem Tri.check1 {D : Bool → SB K → Prop} {h : Nat} {u : KCall K} {t : Bytes} (hu : u.isEcho = true) (hs : Same x z) (so : Sound x) :
    Tri c D (getBit (.check h u 32 t)) (SR.loc c.cd c.nk c.cm σ (getBit (.check h u 32 t))) x z fun a y b z' =>
      b = a ∧ Both x z y z' ∧ z'.known = z.known ∧ y.1.priv = x.1.priv ∧ y.1.names = x.1.names ∧
      (∃ v, seenAt y.1 (x.1.name h) u = some v ∧ a = decide (t = v.take 32)) ∧
      (a = true → isVal (x.1.name h) = false → (look x.1.priv (x.1.name h, u)).isSome) := tri_checkE hu hs so
theorem Tri.acc {D : Big → SB K → Prop} {h : Nat} {u : KCall K} (hu : u.isEcho = true) (hs : Same x z) (so : Sound x) :
    Tri c D (getBig (.eval h u)) (SR.loc c.cd c.nk c.cm σ (getBig (.eval h u))) x z fun a y b z' =>
      b = a ∧ Both x z y z' ∧ z'.known = z.known ∧ y.1.names = x.1.names ∧ valAt y.1 (x.1.name h) u = some a ∧
      NewP x y fun k => k = (x.1.name h, u) ∧ isVal (x.1.name h) = false :=
  tri_evalR (echo_hid hu) (by cases u <;> first | rfl | cases hu) (echo_read hu) hs so
theorem Tri.evalVal {D : Big → SB K → Prop} {h : Nat} {u : KCall K} (hu : hid u = true) (ho : noOwn u = true)
    (hv : isVal (x.1.name h) = true) (hs : Same x z) (so : Sound x) :
    Tri c D (getBig (.eval h u)) (SR.loc c.cd c.nk c.cm σ (getBig (.eval h u))) x z fun a y b z' =>
      b = a ∧ Both x z y z' ∧ z'.known = z.known ∧ y.1.names = x.1.names ∧ valAt y.1 (x.1.name h) u = some a ∧
      NewP x y fun _ => False :=
  (tri_evalR hu ho (by simp [readable, hv]) hs so).mono (fun _ _ _ _ q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1,
    q.2.2.2.2.2.mono fun _ e => by rw [hv] at e; cases e.2⟩) fun _ _ q => q
theorem Tri.tell {D : RAns K → SB K → Prop} {h : Nat} {v : Bytes} (e : x.1.name h = .val v) (hs : Same x z) (so : Sound x) :
    Tri c D (told h) (SR.loc c.cd c.nk c.cm σ (told h)) x z fun a y b z' =>
      b = a ∧ Both x z y z' ∧ z'.known = z.known ∧ y = x ∧ a = .msg {} [] [v] := tri_tell e hs so
/-- The name of an expected tag under a key without bytes. -/
theorem Post.deriveTag {h : Nat} {i j : Id} {th : Y} {w : Wt} (hv : isVal (x.1.name h) = false) :
    Post c (RO.getH (.derive h (.vtag i j th w))) x fun d y => d = x.1.names.length ∧ y = (x.1.push (y.1.name d), x.2) ∧
      y.1.name d = match look x.1.priv (x.1.name h, .vtag i j th w) with
        | some u => .val (u.take 64) | none => .der (x.1.name h) (.vtag i j th w) := post_deriveTag hv
theorem Post.keysUp {s : RWorld K} {P : RProc K} {ns : Id → Y} {cts : Id → K.CT} {rc : List Y} (so : Sound x) (st : Static c s x P) :
    Post c (keysUp c.U c.cap s P ns cts rc) x fun u y => ∀ rid th pk rk, u = some (rid, th, pk, rk) →
      KeysUp c y P ns cts rc rid th pk rk ∧ (rid ∈ s.rids ∨ s.rids.length < c.cap.run) := post_keysUp so st
theorem plain_keysUp (U : Setup) (cap : Caps) (s : RWorld K) (P : RProc K) (ns cts rc) :
    AllQ Plain (keysUp U cap s P ns cts rc) ∧ AllQ Dry (keysUp U cap s P ns cts rc) := allQ_keysUp U cap s P ns cts rc
theorem Post.binds {P : RProc K} {rid th : Y} {rk : List (Id × Nat)} (so : Sound x) (hv : P.sv < x.1.names.length)
    (hn : isVal (x.1.name P.sv) = false) : Post c (binds c.U P rid th rk) x fun b y => Seeds c y P th b.1 := post_binds so hv hn
theorem plain_binds (U : Setup) (P : RProc K) (rid th : Y) (rk) : AllQ Plain (binds U P rid th rk) := allQ_binds U P rid th rk
theorem plain_tagHashes (P : RProc K) (y : Y) (w : Wt) (G : List Id) : AllQ Plain (tagHashes P y w G) := allQ_tagHashes P y w G
theorem Post.mu (k : Key) (m : Bytes) : Post c (liftB (K := K) (muProg k m)) x fun a y => Again (muProg k m) a y.1.τ :=
  post_liftB (nocoin_mu k m)
theorem Post.picks (E : Env) (A : Mat) (R : Par) (cs wh μ ψ I) : Post c (liftB (K := K) (picksOf E A R cs wh μ ψ I)) x
    fun a y => Again (picksOf E A R cs wh μ ψ I) a y.1.τ := post_liftB (nocoin_picksOf E A R cs wh μ ψ I)

end E2E.SR
