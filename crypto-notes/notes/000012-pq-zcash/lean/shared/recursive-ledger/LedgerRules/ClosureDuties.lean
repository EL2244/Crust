import LedgerRules.CoreDuties
/-! The closure duties. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.X.SignedPlans
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key LedgerRules.ChainCircuits.Laws List
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
  {full : Bool} {Q : W → Prop} {E : Env W}
theorem req_eq (p : Plan W) (i) : (coreB o P em Hs low ar full).docSReq ((coreB o P em Hs low ar full).sreq p i) =
    .cons (dSReq (p.fin o P).q) (.ws (p.au :: (p.q.cells.take 1).map fun c => o.H DomainTagNumber.co [p.tmp, c.z])) := rfl
theorem reqB {p : Plan W} (a : (dPlan (p.fin o P)).Cl Q) (th : ∀ c ∈ p.q.cells, Q (o.H DomainTagNumber.co [p.tmp, c.z])) (i) :
    ((coreB o P em Hs low ar full).docSReq ((coreB o P em Hs low ar full).sreq p i)).Cl Q := by
  rw [req_eq]; exact cl_cons.2 ⟨(cl_plan.1 a).2.1, cl_ws.2 (forall_mem_cons.2 ⟨(cl_plan.1 a).2.2.1.1, forall_mem_map.2 fun c m => th c (mem_of_mem_take m)⟩)⟩
theorem dutyB (V : Duty (coreL o P em Hs low ar) E Q) (D : Duty (coreW o P Hs low ar full) E Q) (z : Q (zero o))
    (g : ∀ p : Plan W, (dPlan p).Cl Q → (∀ y ∈ p.links o P, (dFact (.s y.1)).Cl Q ∧ Q (ccw o y)) ∧ ∀ c ∈ p.q.cells, Q (o.H DomainTagNumber.co [p.tmp, c.z])) :
    Duty (coreB o P em Hs low ar full) E Q :=
  have f := fun {p} a => fin_cl z (fun y m => ((g p a).1 y m).2) a
  { V with
    sreq := fun p i a => reqB (f a) (g p a).2 i
    sign := fun p s _ a e => by obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact D.sign p s.1 y (cl_cons.1 a).1 e'
    prove := fun i k l x ss _ fe d t _ a b p q _ e => by
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      have u := V.prove i k l (Plan.fin o P x) ss [] fe d t y a b (f p) q nofun e'
      exact ⟨u.1, forall_mem_append.2 ⟨stepsB (em := em) (Hs := Hs) (low := low) (ar := ar) (full := full) (steps% (fun s m => u.2.1 s (mem_filter.1 m).1)), rowsCl (em := em) (Hs := Hs) (low := low) (ar := ar) (full := full) (g _ (f p)).1⟩, u.2.2⟩
    post := postCl (em := em) (Hs := Hs) (low := low) (ar := ar) (full := full) fun y _ _ a b => V.post y _ _ a (forall_mem_singleton.2 b), claims := fun k a => claimsB (em := em) (Hs := Hs) (low := low) (ar := ar) (full := full) z a (V.claims k a)
    job := fun p l x s e d a b => D.job p l (Plan.fin o P x) s e d a (f b)
    agg := fun _ _ _ t _ a b e => by obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact V.agg _ _ _ t y a b e'
    serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil }
theorem sealB {O} (h : Open o P Hs Q) (hv : P.vt.on = false) (S : Seal (coreAt o P Hs low ar) E Q O) : Seal (coreB o P em Hs low ar full) E Q O :=
  have hd : ∀ (x : PlanRec (coreAt o P Hs low ar)) τ, LedgerRules.Made E x τ → ClReq0 Q x.req → (dHd x.plan.q.hd).Cl Q := fun x _ m hq => by
    obtain ⟨_, _, d, _, _, p, e, _, e1, q, _⟩ := made_K m
    exact q ▸ (h.close (h.draft (fun a => ⟨h.hash, cl_ws.1 (S.host (x.p, a.2)) _ (.tail _ (.head _))⟩) (fun _ hy => hq.1 _ (List.mem_map_of_mem hy)) hq.2.1 hq.2.2.1 hq.2.2.2 e).1 e1).1
  have V := sealL (em := em) h hv S
  have md := fun {x τ} => madeK (E := E) (X := extB o P em Hs low ar full) (x := x) (τ := τ)
  have nk := fun p j => cl_ws.1 (S.pak (p, j)) _ (.tail _ (.head _))
  { V with
    sign := fun _ _ _ e => by obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact signW (low := low) (ar := ar) (full := full) (ride := false) (z := y) h e'
    made := fun _ τ m => S.made _ τ (md m)
    prove := fun x _ dk _ _ _ _ co _ m q _ _ _ e => by
      obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
      have a := fin_hd (P := P) h.z (fun _ _ => h.hash) (hd _ _ (md m) q)
      have u := h.proveC (low := low) (ar := ar) (dk := dk) (ss := x.sigs) (hs := []) (co := co) a (nk x.p) (fun on => nomatch hv.symm.trans on) e'
      exact ⟨(cl_S h).2 u.1, forall_mem_append.2 ⟨stepsB (em := em) (Hs := Hs) (low := low) (ar := ar) (full := full) fun s m => u.2.1 s (mem_filter.1 m).1, rowsCl (em := em) (Hs := Hs) (low := low) (ar := ar) (full := full) fun y m => ⟨links1 h a y m, h.hash⟩⟩, u.2.2⟩
    shown := fun x τ m q c t => have u := (S.shown _ τ (md m) q c t).1; have f := fin_cl (P := P) h.z (fun _ _ => h.hash) u
      ⟨u, reqB f (fun _ _ => h.co ..) x.p, fun l fe d _ => ⟨jobW (low := low) (ar := ar) (full := full) (ride := false) (ch := l) (ss := x.sigs) (f := fe) (d := d) (ks := keys (coreAt o P Hs low ar) E x.p) h f (nk x.p), nofun⟩⟩
    steps := fun _ _ co a b => stepsB (em := em) (Hs := Hs) (low := low) (ar := ar) (full := full) (steps% (V.steps _ _ co a b)), store := fun _ a => stepsB (em := em) (Hs := Hs) (low := low) (ar := ar) (full := full) (steps% (V.store _ a))
    post := postCl (em := em) (Hs := Hs) (low := low) (ar := ar) (full := full) fun y _ _ a b => V.post y _ _ a (forall_mem_singleton.2 b), claims := fun k a => claimsB (em := em) (Hs := Hs) (low := low) (ar := ar) (full := full) h.z a (V.claims k a)
    agg := fun _ _ _ t _ a b e => by obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact V.agg _ _ _ t y a b e'
    serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil }
end LedgerRules.Safe.X.SignedPlans
