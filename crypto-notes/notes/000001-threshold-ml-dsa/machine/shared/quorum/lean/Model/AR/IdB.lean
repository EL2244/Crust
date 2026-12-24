import Model.AR.IdA
import Model.PA.Open2
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
attribute [local irreducible] unifT
variable {K : Kem1}

abbrev VU := VSt × Table Bytes Y × List LSt
abbrev Cx.W (c : Cx) : Setup := wide c.U c.cap
def Steps (c : Cx) (d : Dist Om) (W : World) (u : VU) (q : Cmd) (a : Ans) (W' : World) (u' : VU) : Prop :=
  Eqv ((ctrl c.W c.cap c.E false W q).run (vst c.E c.cap d) u) (.pure ((a, W'), u'))
theorem Steps.ist {c : Cx} {d : Dist Om} {w : IW} {q a W' u'} (h : Steps c d w.1 w.2 q a W' u')
    (nb : ¬ AL.Barred c.W w.1 q := by exact id) : Eqv (ist c.U c.cap c.E d w q) (.pure (a, (W', u'))) := fun f => by
  simp only [AR.ist, Prog.wrap, E_map, E_pure, AL.ctrl1]; rw [if_neg nb, h]; simp
def Does (c : Cx) (u : VU) (W : World) (q : Cmd) (a : Ans) (W' : World) : Prop := ∀ d : Dist Om, Steps c d W u q a W' u
def RW.world (z : RW K) (W : World) : RW K := { z with w := (W, z.w.2) }

section
variable {c : Cx} {x : SB K} {z : RW K}
theorem Tri.steps {q : Cmd} {R : Ans → World → VU → Prop} (h : ∀ ω : Om, ∃ a W' u', R a W' u' ∧ Steps c (.pure ω) z.w.1 z.w.2 q a W' u')
    (nb : ¬ AL.Barred c.W z.w.1 q := by exact id) :
    Tri c No (.ret ()) (AR.idl q) x z fun _ y a z' => y = x ∧ z' = { z with w := z'.w } ∧ R a z'.w.1 z'.w.2 :=
  Tri.idl (R := fun a w => R a w.1 w.2) fun ω => let ⟨a, W', u', r, s⟩ := h ω; ⟨a, (W', u'), r, s.ist nb⟩
theorem Tri.does {q : Cmd} {a : Ans} {W' : World} (h : Does c z.w.2 z.w.1 q a W') (nb : ¬ AL.Barred c.W z.w.1 q := by exact id) :
    Tri c No (.ret ()) (AR.idl q) x z fun _ y b z' => y = x ∧ b = a ∧ z' = z.world W' :=
  (Tri.steps (R := fun b W u => b = a ∧ W = W' ∧ u = z.w.2) (fun ω => ⟨a, W', _, ⟨rfl, rfl, rfl⟩, h _⟩) nb).mono
    (fun _ _ _ z' ⟨e1, e2, e3, e4, e5⟩ => ⟨e1, e3, by rw [e2, show z'.w = (W', z.w.2) from Prod.ext e4 e5]; rfl⟩) fun _ _ e => e
theorem Tri.does_bind {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop} {T : BP K γ} {k' : Ans → M K δ} {q : Cmd}
    {a : Ans} {W' : World} (h : Does c z.w.2 z.w.1 q a W') (H : Tri c F T (k' a) x (z.world W') S)
    (nb : ¬ AL.Barred c.W z.w.1 q := by exact id) :
    Tri c F T ((AR.idl q).bind k') x z S :=
  Tri.bindR (R := fun b z' => b = a ∧ z' = z.world W') (Tri.does h nb) fun _ _ ⟨e1, e2⟩ => by rw [e1, e2]; exact H
theorem M.bind_assoc {α β γ : Type} (T : M K α) (k : α → M K β) (l : β → M K γ) :
    (T.bind k).bind l = T.bind fun a => (k a).bind l := by
  funext y
  show ((T y).bind fun r => k r.1 r.2).bind _ = (T y).bind fun r => (k r.1 r.2).bind _
  generalize T y = P
  induction P with
  | ret a => rfl
  | ask q u ih => exact congrArg _ (funext ih)
  | coin d u ih => exact congrArg _ (funext ih)
end

variable {c : Cx} {W : World} {v : VSt} {τ : Table Bytes Y} {L : List LSt} {h n t : Nat} {P : Proc} {ns : Id → Nat} {cs : List Common}
  {k : Key} {ω ω₀ : Om} {p : Pin} {r : RunSt} {x : Reply} {R : Par}

noncomputable def after1 (R : Par) (ω₀ ω : Om) (p : Pin) (r : RunSt) (y : RunIn) : LSt :=
  some (R, p.merge ω₀ ω, p.need R r y, (R.step (p.merge ω₀ ω) r y).2)
theorem idxOf_get {l : List Rid} {a : Rid} (nd : ∀ m : Nat, l[m]? = some a → m = n) (e : l[n]? = some a) : l.idxOf? a = some n := by
  cases q : l.idxOf? a with
  | none => exact absurd (List.mem_of_getElem? e) (List.idxOf?_eq_none_iff.1 q)
  | some m => obtain ⟨a1, b, _⟩ := List.idxOf?_eq_some_iff.1 q; rw [nd m (by rw [List.getElem?_eq_getElem a1, b])]
theorem steps_peek {rid : Rid} {i lk kn m} (hf : HeadForm c.W rid.hd) (hn : W.runs.idxOf? rid = some n)
    (hL : L[n]? = some (some (R, ω₀, p, r))) (hm : (R.step (p.merge ω₀ ω) r (.peek i ⟨lk, kn, .nil⟩)).1 = .msg m) :
    Steps c (.pure ω) W (v, τ, L) (.peek rid.hd rid.name rid.ns i lk kn) (.out (.msg m)) W
      (v, τ, L.set n (after1 R ω₀ ω p r (.peek i ⟨lk, kn, .nil⟩))) := fun f => by
  simp only [ctrl, preview, if_neg (not_not_intro hf), hn]
  rw [em_act c.E c.cap v τ L ω hL i (.peek i ⟨lk, kn, .nil⟩) _ _ v rfl, hm]; simp [emStrip, emKeep, Prog.run, after1]
theorem steps_peek_new {rid : Rid} {i lk kn m} (hf : HeadForm c.W rid.hd) (hn : rid ∉ W.runs) (hc : W.runs.length < c.cap.run)
    (hk : v.kinds.length = W.runs.length) (hL : L[W.runs.length]? = some none)
    (hm : ((c.W.par rid.hd).step ω .init (.peek i ⟨lk, kn, .nil⟩)).1 = .msg m) :
    Steps c (.pure ω) W (v, τ, L) (.peek rid.hd rid.name rid.ns i lk kn) (.out (.msg m)) { W with runs := W.runs ++ [rid] }
      ({ v with kinds := v.kinds ++ [rid.hd.kind] }, τ,
        L.set W.runs.length (after1 (c.W.par rid.hd) zeroOm ω .none .init (.peek i ⟨lk, kn, .nil⟩))) := fun f => by
  simp only [ctrl, preview, if_neg (not_not_intro hf), List.idxOf?_eq_none_iff.2 hn, if_neg (Nat.not_le.2 hc)]
  rw [em_new c.E c.cap _ v τ L _ (PA.par_ok hf) (hk ▸ hL), hk,
    em_act c.E c.cap _ τ _ ω (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hL).1) i (.peek i ⟨lk, kn, .nil⟩) _ _ _ rfl]
  rw [Fr.merge_none, hm]; simp [emStrip, emKeep, Prog.run, after1, Fr.merge_none, Setup.par]
structure Up (W : World) (h n : Nat) (ns : Id → Nat) (P : Proc) (cs : Option (List Common)) : Prop where
  here : W.procs[h]? = some P
  dead : P.dead = false
  run : P.run = some (n, ns)
  cs : P.cs = cs
theorem reply_run (U : Up W h n ns P none) (hL : L[n]? = some (some (R, ω₀, p, r))) (f) :
    ((ctrl c.W c.cap c.E false W (.reply h x)).run (vst c.E c.cap (.pure ω)) (v, τ, L)).E f =
      ((coordinator c.W c.cap W h P n ns (emStrip (R.step (p.merge ω₀ ω) r (.reply P.i x)).1)).run (vst c.E c.cap (.pure ω))
        (emKeep v n P.i (R.step (p.merge ω₀ ω) r (.reply P.i x)).1, τ, L.set n (after1 R ω₀ ω p r (.reply P.i x)))).E f := by
  simp only [ctrl, U.here, U.dead, U.run, U.cs]
  exact em_act c.E c.cap v τ L ω hL P.i (.reply P.i x) _ _ v rfl f
theorem steps_msg {m} (U : Up W h n ns P none) (hL : L[n]? = some (some (R, ω₀, p, r)))
    (hm : (R.step (p.merge ω₀ ω) r (.reply P.i x)).1 = .msg m) :
    Steps c (.pure ω) W (v, τ, L) (.reply h x) (.out (.msg m)) W (v, τ, L.set n (after1 R ω₀ ω p r (.reply P.i x))) := fun f => by
  rw [reply_run U hL, hm]; simp [emStrip, emKeep, Prog.run, coordinator]
theorem steps_passK {o fst} (U : Up W h n ns P none) (hL : L[n]? = some (some (R, ω₀, p, r)))
    (hm : (R.step (p.merge ω₀ ω) r (.reply P.i x)).1 = .pass o cs fst) (hk : P.hd.kind = .keygen) (hc : n ∈ W.kgs ∨ W.kgs.length < c.cap.kg) :
    Steps c (.pure ω) W (v, τ, L) (.reply h x) (.out (.msg { sum := fst }))
      { W.put h { P with cs := some cs, sent := fst } with kgs := if n ∈ W.kgs then W.kgs else W.kgs ++ [n] }
      ({ v with out := upd2 v.out n P.i o }, τ, L.set n (after1 R ω₀ ω p r (.reply P.i x))) := fun f => by
  rw [reply_run U hL, hm]
  simp only [emStrip, emKeep, coordinator, passed, hk, if_neg (fun q : n ∉ W.kgs ∧ c.cap.kg ≤ W.kgs.length => hc.elim q.1 (by have := q.2; omega))]
  simp [say, Prog.run]
theorem steps_passB {o fst e} (U : Up W h n ns P none) (hL : L[n]? = some (some (R, ω₀, p, r)))
    (hm : (R.step (p.merge ω₀ ω) r (.reply P.i x)).1 = .pass o cs fst) (hk : P.hd.kind = .batch)
    (hc : n ∈ W.bats ∨ W.blocks + P.hd.K / 4 ≤ c.cap.blk) (he : e = form c.E o (v.key n P.i).sec (.load (rhoAt P.key) P.hd.K)) :
    Steps c (.pure ω) W (v, τ, L) (.reply h x) (.out (.msg { ent := e }))
      { W.put h { P with cs := some cs, sent := e } ((P.at c.W n (cs, none)).mkTags .load (syms (c.W.par P.hd).f e)) with
        bats := if n ∈ W.bats then W.bats else n :: W.bats, blocks := if n ∈ W.bats then W.blocks else W.blocks + P.hd.K / 4 }
      ({ v with out := upd2 v.out n P.i o }, τ, L.set n (after1 R ω₀ ω p r (.reply P.i x))) := fun f => by
  rw [reply_run U hL, hm]
  simp only [emStrip, emKeep, coordinator, passed, hk,
    if_neg (fun q : n ∉ W.bats ∧ c.cap.blk < W.blocks + P.hd.K / 4 => hc.elim q.1 (by have := q.2; omega))]
  rw [em_form]
  have : upd2 v.out n P.i o n P.i = o := by simp [upd2, upd]
  simp [say, Prog.run, this, he]
noncomputable def wroteW (c : Cx) (W : World) (h n : Nat) (ns : Id → Nat) (P : Proc) (cs : List Common) (k : Key) : World :=
  { W.put h { P with cs := some cs, sent := .nil } ((P.at c.W n (cs, none)).mkTags .stored fun _ => .nil) with
    disk := upd W.disk P.p (some ⟨.at P.hd P.name ns cs, P.name, k, fun j => if P.hd.kind = .reshare then P.link (j + 128) else P.link j⟩)
    log := .wrote n P.p k :: W.log }
def wroteV (v : VSt) (n : Nat) (P : Proc) (d : Vec) : VSt :=
  { v with disk := upd v.disk P.p (stored (v.kinds.getD n .batch) (v.out n P.i) d) }
theorem write_run {d : Dist Om} {dv : Vec} (hd : W.disk P.p = none) (f) :
    ((write c.W W h P n ns cs k dv).run (vst c.E c.cap d) (v, τ, L)).E f =
      f ((.out (.msg {}), wroteW c W h n ns P cs k), (wroteV v n P dv, τ, L)) := by
  unfold write; rw [if_neg (not_not_intro hd), em_store]; simp [say, Prog.run, wroteW, wroteV]
theorem steps_passR {o fst} (U : Up W h n ns P none) (hL : L[n]? = some (some (R, ω₀, p, r)))
    (hm : (R.step (p.merge ω₀ ω) r (.reply P.i x)).1 = .pass o cs fst) (hk : P.hd.kind = .reshare) (hy : P.key = some k)
    (hd : W.disk P.p = none) :
    Steps c (.pure ω) W (v, τ, L) (.reply h x) (.out (.msg {})) (wroteW c W h n ns P cs k)
      (wroteV { v with out := upd2 v.out n P.i o } n P (cs.getD 2 .nil).sum, τ, L.set n (after1 R ω₀ ω p r (.reply P.i x))) := fun f => by
  rw [reply_run U hL, hm]
  simp only [emStrip, emKeep, coordinator, passed, hk, hy]
  rw [write_run hd, E_pure]

end E2E.AR
