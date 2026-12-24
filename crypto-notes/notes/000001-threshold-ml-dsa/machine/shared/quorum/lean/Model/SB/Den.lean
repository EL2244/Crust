import Model.SB.Seal
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
variable {K : Kem1} {nk cm : Nat} {cd : Codec}

noncomputable def rstep (cd : Codec) (nk cm : Nat) : Step (RS K) (BQ K) (BA K) := Prog.wrap (boxJ cd) (kst K nk cm)
noncomputable def istep (cd : Codec) (nk cm : Nat) : Step (ISt K × KS K) (BQ K) (BA K) := Prog.wrap (boxI cd true) (kst K nk cm)
theorem lazy_cases {X Z : Type} [DecidableEq X] {u : List Z} {τ : Table X Z} {x : X} {r : Z × Table X Z} (h : (lazy u τ x).Supp r) :
    r.2 = τ ∨ r.2 = (x, r.1) :: τ := by
  unfold lazy at h; split at h
  · rw [supp_pure h]; exact Or.inl rfl
  · obtain ⟨y, _, e⟩ := supp_map h; rw [e]; exact Or.inr rfl

noncomputable def wk (nk : Nat) (k : KS K) (p : Party) : Dist (KS K × (K.EK × K.DK)) := withKey K.toKem nk k p fun s x => .pure (s, x)
theorem E_withKey {α : Type} (k : KS K) (p : Party) (f : KS K → K.EK × K.DK → Dist α) (Ψ : α → Rat) :
    (withKey K.toKem nk k p f).E Ψ = (wk nk k p).E fun y => (f y.1 y.2).E Ψ := by
  unfold wk withKey; split
  · simp
  · split <;> simp
theorem wk_kemOf (s : ISt K) (k : KS K) (G : Gv K) (p : Party) (Ψ : KS K × (K.EK × K.DK) → Rat) :
    (wk nk (kemOf s k G) p).E Ψ = (wk nk k p).E fun y => Ψ (kemOf s y.1 G, y.2) := by
  have h1 : (kemOf s k G).keys = k.keys := rfl
  have h2 : (kemOf s k G).nk = k.nk := rfl
  unfold wk withKey
  rw [h1, h2]
  cases k.keys p with
  | some x => simp only [E_pure]
  | none => by_cases c : nk ≤ k.nk <;> simp only [c, if_true, if_false, E_zero_dist, E_bind, E_pure]; rfl
theorem wk_supp {k : KS K} {p : Party} {y : KS K × (K.EK × K.DK)} (hk : ∀ p x, k.keys p = some x → K.gen.Supp x)
    (h : (wk nk k p).Supp y) : y.1.made = k.made ∧ K.gen.Supp y.2 ∧ ∀ p x, y.1.keys p = some x → K.gen.Supp x := by
  unfold wk withKey at h; split at h
  · rename_i x hx; rw [supp_pure h]; exact ⟨rfl, hk p x hx, hk⟩
  · split at h
    · obtain ⟨w, hw, _⟩ := h; simp [Dist.zero] at hw
    · obtain ⟨x, hx, h⟩ := supp_bind h
      rw [supp_pure h]
      refine ⟨rfl, hx, fun p' x' e => ?_⟩
      simp only [E2E.upd] at e; split at e
      · exact Option.some.inj e ▸ hx
      · exact hk p' x' e
def bump (k : KS K) (p : Party) : KS K := { k with cnt := E2E.upd k.cnt p (k.cnt p + 1) }
noncomputable def decKey (k : KS K) (p : Party) (ct : K.CT) (x : K.EK × K.DK) : Fin 32 → Fin 256 :=
  match k.made.find? fun e => e.1 = p ∧ e.2.1 = ct with | some e => e.2.2 | none => K.dec x.2 ct
theorem K_ek (k : KS K) (p : Party) (Ψ) : (kst K nk cm k (.ek p)).E Ψ = (wk nk k p).E fun y => Ψ (.ek y.2.1, y.1) := by
  show (withKey K.toKem nk k p _).E Ψ = _; rw [E_withKey]; simp
theorem K_dec (k : KS K) (p : Party) (ct) (Ψ) :
    (kst K nk cm k (.dec p ct)).E Ψ = (wk nk k p).E fun y => Ψ (.key (decKey y.1 p ct y.2), y.1) := by
  show (withKey K.toKem nk k p _).E Ψ = _; rw [E_withKey]; simp only [E_pure]
  refine E_congr _ fun y => ?_
  unfold decKey
  cases List.find? (fun e : Party × K.CT × (Fin 32 → Fin 256) => decide (e.1 = p ∧ e.2.1 = ct)) y.1.made <;> rfl
theorem K_enc (k : KS K) (p : Party) (Ψ) : (kst K nk cm k (.enc p)).E Ψ = (wk nk k p).E fun y =>
    if cm ≤ y.1.cnt p then 0 else (K.enc y.2.1).E fun r => (unifT (Fin 32 → Fin 256)).E fun κ =>
      Ψ (.ct r.1 κ, { bump y.1 p with made := (p, r.1, κ) :: y.1.made }) := by
  show (withKey K.toKem nk k p _).E Ψ = _; rw [E_withKey]
  exact E_congr _ fun y => by split <;> simp [bump]

noncomputable def accT (th : Y) (i : Id) (w : Wt) : List (Id × Nat) → (List Bytes → RS K → Rat) → RS K → Rat
  | [], F => F []
  | x :: l, F => acc (fun r => .key (jval r.1 x.2) (.vtag x.1 i th w)) fun a => accT th i w l fun t => F (a.take 64 :: t)
theorem Fn.accT {th i w} (l : List (Id × Nat)) {F : List Bytes → RS K → Rat} (hF : ∀ t, Fn (F t)) : Fn (accT th i w l F) := by
  induction l generalizing F with
  | nil => exact hF []
  | cons x l ih => exact Fn.acc (fun a => ih fun t => hF _) fun _ _ h => h.key _ _

theorem E_callJ {α : Type} (r : RS K) (c : Call K) (f : ISt K → Big → KP K α) (Ψ : α × KS K → Rat) :
    IV nk cm (callJ r.1 c f) r.2 Ψ = acc (fun _ => c) (fun b r' => IV nk cm (f r'.1 b) r'.2 Ψ) r := by
  simp only [IV, callJ, Prog.run, E_bind, acc]; rfl
theorem E_tagsJ {α : Type} {th i w} (l : List (Id × Nat)) (r : RS K) (f : ISt K → List Bytes → KP K α) (Ψ : α × KS K → Rat) :
    IV nk cm (tagsJ th i w l r.1 f) r.2 Ψ = accT th i w l (fun t r' => IV nk cm (f r'.1 t) r'.2 Ψ) r := by
  induction l generalizing r f with
  | nil => rfl
  | cons x l ih =>
    rw [tagsJ, E_callJ]
    exact E_congr _ fun y : Big × Table (Call K) Big => ih (setRo r y.2) _
section real
variable (r : RS K) (Φ : BA K × RS K → Rat)
theorem R_def (q) : (rstep cd nk cm r q).E Φ = IV nk cm (boxJ cd r.1 q) r.2 fun y => Φ (y.1.1, (y.1.2, y.2)) := by
  simp only [rstep, Prog.wrap, E_map, IV]
local macro "den" : tactic => `(tactic| simp only [R_def, IV, boxJ, boxI, callJ, ISt.give, ISt.again, Prog.run, E_map, E_bind, E_pure])
theorem R_hash (x) : (rstep cd nk cm r (.hash x)).E Φ =
    (lazy (univ Y) r.1.τ x).E fun y => Φ (.y y.1, ({ r.1 with τ := y.2 }, r.2)) := by den
theorem R_ro (c) : (rstep cd nk cm r (.ro c)).E Φ = acc (fun _ => c) (fun b r' => Φ (.big b, r')) r := by den; rfl
theorem R_mention (y) : (rstep cd nk cm r (.mention y)).E Φ = Φ (.bit true, r) := by den
theorem R_hedge (p) : (rstep cd nk cm r (.hedge p)).E Φ = Φ (.h r.1.names.length, pushN r (.hedge p)) := by den; rfl
theorem R_check (a c n tag) : (rstep cd nk cm r (.check a c n tag)).E Φ =
    acc (fun r => .key (jval r.1 a) c) (fun b r' => Φ (.bit (decide (tag = b.take n)), r')) r := by den; rfl
theorem R_pair (a b i j cx lo hi) : (rstep cd nk cm r (.pair a b i j cx lo hi)).E Φ =
    acc (fun r => .key (jval r.1 a) (.pair i j cx lo hi)) (fun x => acc (fun r => .key (jval r.1 b) (.pair j i cx lo hi))
      fun y r' => Φ (.h r'.1.names.length, pushN r' (.val (xorB (x.take 64) (y.take 64))))) r := by den; rfl
theorem R_seal (a th i w m hs) : (rstep cd nk cm r (.seal a th i w m hs)).E Φ =
    accSeal cd a th i w m hs (fun x r' => Φ (.bytes x, r')) r := by den; rfl
theorem R_sum (a b) : (rstep cd nk cm r (.sum a b)).E Φ = Φ (.bit (decide (b = jval r.1 a)), r) := by den
theorem R_tell (a) : (rstep cd nk cm r (.tell a)).E Φ = Φ (.bytes (jval r.1 a), r) := by den
theorem R_vkey (th i w l) : (rstep cd nk cm r (.vkey th i w l)).E Φ =
    accT th i w l (fun t r' => Φ (.h r'.1.names.length, pushN r' (.val (sumOf t)))) r := by
  rw [R_def, boxJ, E_tagsJ]; congr 1; funext t r'; simp only [IV, ISt.give, Prog.run, E_pure]; rfl
theorem R_ek (p) : (rstep cd nk cm r (.ek p)).E Φ = (wk nk r.2 p).E fun y => Φ (.ek y.2.1, (r.1, y.1)) := by
  den; rw [K_ek]; simp only [Prog.run, E_pure]
theorem R_dec (p ct) : (rstep cd nk cm r (.dec p ct)).E Φ = (wk nk r.2 p).E fun y =>
    Φ (.h r.1.names.length, pushN ({ r.1 with decd := ct :: r.1.decd }, y.1) (.val (bytesOf (decKey y.1 p ct y.2)))) := by
  den; rw [K_dec]
  have : (r.1.made.find? fun e => decide ((false = true) ∧ e.1 = p ∧ e.2.1 = ct)) = none := by simp
  simp only [this, Prog.run, E_pure]; rfl
theorem R_derive_val {a v} (c) (h : r.1.name a = .val v) : (rstep cd nk cm r (.derive a c)).E Φ =
    acc (fun r => .key (jval r.1 a) c) (fun x r' => Φ (.h r'.1.names.length, pushN r' (.val (x.take c.len)))) r := by
  have e : jval r.1 a = v := by simp only [jval, h]
  simp only [R_def, IV, boxJ, h, callJ, ISt.give, Prog.run, E_bind, E_pure, acc, e]; rfl
theorem R_derive_tree {a} (c) (h : ¬ isVal (r.1.name a)) (hc : ¬ seedCall c) : (rstep cd nk cm r (.derive a c)).E Φ =
    Φ (.h r.1.names.length, pushN r (.der (r.1.name a) c)) := by
  rw [R_def]; simp only [boxJ]
  cases e : r.1.name a <;> first | (rw [e] at h; exact (h trivial).elim) | skip
  all_goals cases c <;> first | exact (hc trivial).elim | (simp only [IV, ISt.give, Prog.run, E_pure]; rfl)
theorem R_derive_seed {a} (c) (h : ¬ isVal (r.1.name a)) (hc : seedCall c) : (rstep cd nk cm r (.derive a c)).E Φ =
    (lazy (univ Big) r.1.priv (r.1.name a, c)).E fun x =>
      Φ (.h r.1.names.length, pushN ({ r.1 with priv := x.2 }, r.2) (.val (x.1.take 64))) := by
  rw [R_def]; simp only [boxJ]
  cases c <;> first | exact hc.elim | skip
  cases e : r.1.name a <;> first
    | (rw [e] at h; exact (h trivial).elim) | (simp only [IV, ISt.under, ISt.give, Prog.run, E_bind, E_pure]; rfl)
theorem R_eval_val {a v} (c) (h : r.1.name a = .val v) : (rstep cd nk cm r (.eval a c)).E Φ =
    acc (fun r => .key (jval r.1 a) c) (fun x r' => Φ (.big x, r')) r := by
  have e : jval r.1 a = v := by simp only [jval, h]
  simp only [R_def, IV, boxJ, h, callJ, Prog.run, E_bind, E_pure, acc, e]; rfl
theorem R_eval_tree {a} (c) (h : ¬ isVal (r.1.name a)) : (rstep cd nk cm r (.eval a c)).E Φ =
    (lazy (univ Big) r.1.priv (r.1.name a, c)).E fun x => Φ (.big x.1, ({ r.1 with priv := x.2 }, r.2)) := by
  rw [R_def]; simp only [boxJ]
  cases e : r.1.name a <;> first | (rw [e] at h; exact (h trivial).elim) | simp only [IV, ISt.under, Prog.run, E_bind, E_pure]
theorem R_enc (cv tk i j p) : (rstep cd nk cm r (.enc cv tk i j p)).E Φ = match look r.1.encs ((r.1.name cv, tk), i, j, .inl p) with
    | some c => Φ (.ct c.1 r.1.names.length, pushN r c.2)
    | none => (wk nk r.2 p).E fun y => if cm ≤ y.1.cnt p then 0 else (K.enc y.2.1).E fun x =>
      if x.1 ∈ r.1.made.map (·.2.1) ∨ x.1 ∈ r.1.decd then 0 else (unifT (Fin 32 → Fin 256)).E fun κ =>
        Φ (.ct x.1 r.1.names.length, (withEnc r.1 ((r.1.name cv, tk), i, j, .inl p) p x.1 (.val (bytesOf κ)),
          { bump y.1 p with made := (p, x.1, κ) :: y.1.made })) := by
  rw [R_def]; simp only [boxJ, boxI]
  cases look r.1.encs ((r.1.name cv, tk), i, j, .inl p) with
  | some c => simp only [IV, ISt.again, Prog.run, E_pure]; rfl
  | none =>
    simp only [IV, Prog.run, E_bind]; rw [K_enc]
    refine E_congr _ fun y => ?_
    split
    · rfl
    · refine E_congr _ fun x => ?_
      by_cases c : x.1 ∈ r.1.made.map (·.2.1) ∨ x.1 ∈ r.1.decd
      · simp only [if_pos c, E_fail, E_zero]
      · simp only [if_neg c, Bool.false_eq_true, if_false, ISt.again, Prog.run, E_pure]; rfl
theorem R_encTo (cv tk i j e) : (rstep cd nk cm r (.encTo cv tk i j e)).E Φ = match look r.1.encs ((r.1.name cv, tk), i, j, .inr e) with
    | some c => Φ (.ct c.1 r.1.names.length, pushN r c.2)
    | none => (K.enc e).E fun x => Φ (.ct x.1 r.1.names.length, pushN ({ r.1 with
        encs := (((r.1.name cv, tk), i, j, .inr e), (x.1, .val (bytesOf x.2))) :: r.1.encs }, r.2) (.val (bytesOf x.2))) := by
  rw [R_def]; simp only [boxJ, boxI]
  cases look r.1.encs ((r.1.name cv, tk), i, j, .inr e) with
  | some c => simp only [IV, ISt.again, Prog.run, E_pure]; rfl
  | none => simp only [IV, ISt.again, Prog.run, E_bind, E_pure]; rfl
end real

theorem Same.kem' {r r' : RS K} (h : Same r r') (k : KS K) : Same (r.1, k) (r'.1, k) :=
  ⟨h.τ, h.ro, h.names, h.priv, h.encs, h.made, h.decd, rfl⟩
theorem Same.encs' {r r' : RS K} (h : Same r r') (y c) : Same ({ r.1 with encs := (y, c) :: r.1.encs }, r.2)
    ({ r'.1 with encs := (y, c) :: r'.1.encs }, r'.2) :=
  ⟨h.τ, h.ro, h.names, h.priv, fun x => by
    show look ((y, c) :: r.1.encs) x = look ((y, c) :: r'.1.encs) x
    rw [look_cons, look_cons, h.encs], h.made, h.decd, h.kem⟩
theorem Same.withEnc {r r' : RS K} (h : Same r r') (y p ct n) (k : KS K) : Same (withEnc r.1 y p ct n, k) (withEnc r'.1 y p ct n, k) :=
  ⟨h.τ, h.ro, congrArg (· ++ [n]) h.names, h.priv, (h.encs' y (ct, n)).encs, congrArg (ct :: ·) h.made, h.decd, rfl⟩
theorem Fn.pushH {F : BA K → RS K → Rat} (hF : ∀ a, Fn (F a)) (n : KN K) : Fn fun r => F (.h r.1.names.length) (pushN r n) :=
  ⟨fun r r' h => by show F _ _ = F _ _; rw [h.names]; exact (hF _).resp _ _ (h.pushN n), fun _ => (hF _).nn _, fun _ => (hF _).le _⟩
theorem E_lazy_same {X Z : Type} [DecidableEq X] (u : List Z) {τ τ' : Table X Z} (x : X) (h : ∀ y, look τ y = look τ' y)
    {A A' : Z × Table X Z → Rat} (hA : ∀ z t t', (∀ y, look t y = look t' y) → A (z, t) = A' (z, t')) :
    (lazy u τ x).E A = (lazy u τ' x).E A' := by
  cases e : look τ x with
  | some b => rw [E_lazy_some e, E_lazy_some (h x ▸ e)]; exact hA _ _ _ h
  | none =>
    rw [E_lazy_none e, E_lazy_none (h x ▸ e)]
    exact E_congr _ fun b => hA _ _ _ fun y => by rw [look_cons, look_cons, h]
theorem Fn.step {F : BA K → RS K → Rat} (hF : ∀ a, Fn (F a)) (q : BQ K) :
    Fn fun r => (rstep cd nk cm r q).E fun y => F y.1 y.2 := by
  refine ⟨fun r r' h => ?_, fun r => E_nonneg _ fun _ => (hF _).nn _, fun r => E_le_const _ (by decide) fun _ _ => (hF _).le _⟩
  have hv : ∀ a, (∃ v, r.1.name a = .val v) ∨ ¬ isVal (r.1.name a) := fun a => by
    cases r.1.name a <;> first | exact .inl ⟨_, rfl⟩ | exact .inr id
  cases q with
  | hash x =>
    rw [R_hash, R_hash, h.τ]; exact E_congr _ fun y => (hF _).resp _ _ ⟨rfl, h.ro, h.names, h.priv, h.encs, h.made, h.decd, h.kem⟩
  | ro c => rw [R_ro, R_ro]; exact (Fn.acc (fun b => hF (.big b)) fun _ _ _ => rfl).resp _ _ h
  | mention y => rw [R_mention, R_mention]; exact (hF _).resp _ _ h
  | hedge p => rw [R_hedge, R_hedge]; exact (Fn.pushH hF _).resp _ _ h
  | check a c n tag => rw [R_check, R_check]; exact (Fn.acc (fun b => hF _) fun _ _ h => h.key a c).resp _ _ h
  | pair a b i j cx lo hi =>
    rw [R_pair, R_pair]
    exact (Fn.acc (fun x => Fn.acc (fun y => Fn.pushH hF _) fun _ _ h => h.key b _) fun _ _ h => h.key a _).resp _ _ h
  | «seal» a th i w m hs => rw [R_seal, R_seal]; exact (Fn.accSeal fun c => hF (.bytes c)).resp _ _ h
  | sum a b => rw [R_sum, R_sum, h.jval]; exact (hF _).resp _ _ h
  | tell a => rw [R_tell, R_tell, h.jval]; exact (hF _).resp _ _ h
  | vkey th i w l => rw [R_vkey, R_vkey]; exact (Fn.accT l fun t => Fn.pushH hF _).resp _ _ h
  | ek p => rw [R_ek, R_ek, h.kem]; exact E_congr _ fun y => (hF _).resp _ _ (h.kem' _)
  | dec p ct =>
    rw [R_dec, R_dec, h.kem, show r.1.names.length = r'.1.names.length by rw [h.names]]
    exact E_congr _ fun y => (hF _).resp _ _ (Same.pushN (r := ({ r.1 with decd := ct :: r.1.decd }, y.1))
      (r' := ({ r'.1 with decd := ct :: r'.1.decd }, y.1))
      ⟨h.τ, h.ro, h.names, h.priv, h.encs, h.made, congrArg (ct :: ·) h.decd, rfl⟩ _)
  | derive a c =>
    rcases hv a with ⟨v, e⟩ | e
    · rw [R_derive_val _ _ c e, R_derive_val _ _ c (h.name a ▸ e)]
      exact (Fn.acc (fun x => Fn.pushH hF _) fun _ _ h => h.key a c).resp _ _ h
    · by_cases sc : seedCall c
      · rw [R_derive_seed _ _ c e sc, R_derive_seed _ _ c (h.name a ▸ e) sc, ← h.name, ← h.names]
        exact E_lazy_same _ _ h.priv fun z t t' ht => (hF _).resp _ _ (Same.pushN (r := ({ r.1 with priv := t }, r.2))
          (r' := ({ r'.1 with priv := t' }, r'.2)) ⟨h.τ, h.ro, h.names, ht, h.encs, h.made, h.decd, h.kem⟩ _)
      · rw [R_derive_tree _ _ c e sc, R_derive_tree _ _ c (h.name a ▸ e) sc, ← h.name]; exact (Fn.pushH hF _).resp _ _ h
  | eval a c =>
    rcases hv a with ⟨v, e⟩ | e
    · rw [R_eval_val _ _ c e, R_eval_val _ _ c (h.name a ▸ e)]; exact (Fn.acc (fun x => hF _) fun _ _ h => h.key a c).resp _ _ h
    · rw [R_eval_tree _ _ c e, R_eval_tree _ _ c (h.name a ▸ e), ← h.name]
      exact E_lazy_same _ _ h.priv fun z t t' ht => (hF _).resp _ _ ⟨h.τ, h.ro, h.names, ht, h.encs, h.made, h.decd, h.kem⟩
  | enc cv tk i j p =>
    rw [R_enc, R_enc, ← h.name, ← h.encs, ← h.names, ← h.kem, ← h.made, ← h.decd]
    cases look r.1.encs ((r.1.name cv, tk), i, j, .inl p) with
    | some c => exact (hF _).resp _ _ (h.pushN _)
    | none =>
      refine E_congr _ fun y => ?_
      split
      · rfl
      · refine E_congr _ fun x => ?_
        split
        · rfl
        · exact E_congr _ fun κ => (hF _).resp _ _ (h.withEnc _ _ _ _ _)
  | encTo cv tk i j e =>
    rw [R_encTo, R_encTo, ← h.name, ← h.encs, ← h.names]
    cases look r.1.encs ((r.1.name cv, tk), i, j, .inr e) with
    | some c => exact (hF _).resp _ _ (h.pushN _)
    | none => exact E_congr _ fun x => (hF _).resp _ _ ((h.encs' _ _).pushN _)

theorem I_def (s : ISt K) (k : KS K) (X : BA K × (ISt K × KS K) → Rat) (q) :
    (istep cd nk cm (s, k) q).E X = IV nk cm (boxI cd true s q) k fun y => X (y.1.1, (y.1.2, y.2)) := by
  simp only [istep, Prog.wrap, E_map, IV]

end E2E.SB
