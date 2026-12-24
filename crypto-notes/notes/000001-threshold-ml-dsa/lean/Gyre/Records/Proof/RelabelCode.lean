import Gyre.Records.Proof.RelabelPath
/-! # Honest code in game 3 and in game 4 -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask rowsOf dealt slice pick)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type} {g : Whole p π} {wd : Batch p π → Script p π → ℕ} {keys : ℕ → Party p → Key} {enc : Text p π → Bytes}
  {z : Seeds p.N π} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq} {m : Mem p π} {f : Full p π} {T : Big p π} {u : Full p π × Big p π}

theorem Path.couples_bad {Q σ τ : Type} {R : Q → Type} {ok : Q → Prop} {ans : (x : Q) → R x → Prop} {post : α → Prop}
    {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Bad : τ → Prop}
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (hh : ∀ x s t, ok x → Rel s t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ ans x r.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    {c : Prog Q R α} (hc : Path ok ans post c) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ post r.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hc, hs⟩)
  | draw l k ih => exact cthen (Coupled.refl l) fun b b' e => by subst e; exact ih b (hc b) hs
  | ask x k ih =>
    refine cthen (hh x s t hc.1 hs) fun r r' e => ?_
    rcases e with e | ⟨e1, e2, e3⟩
    · exact Coupled.of_forall _ fun b hb _ => .inl (lawWith_inv (Inv := Bad) stays _ e b hb)
    · have := ih r.1 (hc.2 r.1 e2) e3; rwa [e1] at this ⊢
theorem LL_closed (c : Prog Empty Nil α) : LL g (closed c) T = (Env.closed.law c).map (·, T) := by
  rw [← fixed_closed g]
  induction c with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x => exact x.elim
theorem RR_closed (c : Prog Empty Nil α) (F : Shadow p π → α → β × Shadow p π) :
    RR g (fun s => F s <$> closed c) u = (Env.closed.law c).map fun a => ((F u.1.shadow a).1, { u.1 with shadow := (F u.1.shadow a).2 }, u.2) := by
  rw [← fixed_closed g]
  induction c with
  | ret a => exact (PMF.pure_map ..).trans (PMF.pure_map (fun a => ((F u.1.shadow a).1, ({ u.1 with shadow := (F u.1.shadow a).2 } : Full p π), u.2)) a).symm
  | draw l k ih => exact (PMF.map_bind ..).trans ((congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm)
  | ask x => exact x.elim
theorem LL_still {c : Tabs p π α} {ans post} (h : Path (fun _ => False) ans post c) : ∀ r ∈ (LL g c T).support, post r.1 := by
  induction c with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hb
  | ask x => exact h.1.elim
variable (g z keys) in
def hostL (m : Mem p π) (x : Service p.N π ⊕ In p π) (t : Book p.N π × Big p π) : PMF (Two Service.Reply In.Out x × Book p.N π × Big p π) :=
  (LL g (serving 3 z keys m x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2)
theorem LL_inside (c : Code p π α) : LL g (inside 3 z keys m c) T =
    (lawWith (hostL g keys z m) c (m.book, T)).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [inside_eq, LL, via_serve, lawWith_serve_eq]; rfl
theorem RR_trueRun (c : Code p π α) : RR g (trueRun z wd ω gf c) u = lawWith (fun x => RR g (codeHost z wd ω gf x)) c u := by
  induction c generalizing u with
  | ret a => exact RR_pure ..
  | draw l k ih => exact (PMF.map_bind ..).trans (congrArg l.bind (funext fun b => ih b))
  | ask x k ih =>
    have : trueRun z wd ω gf (.ask x k) = codeHost z wd ω gf x >>= fun r => trueRun z wd ω gf (k r) := by funext s; cases x <;> rfl
    rw [this, RR_bind]; exact congrArg _ (funext fun r => ih _)
/-- The values of honest reads of masks and hashes. -/
def HeldL (g : Whole p π) (keys : ℕ → Party p → Key) (z : Seeds p.N π) : (x : In p π) → x.Out → Prop
  | .mask b K ct sid i l κ, v => v = if b = false ∧ secret z (sid.1.record.keys l) ct = some K then
      gPriv g (.mask b K ct sid i l κ) else gPub g (.mask b K ct sid i l κ)
  | .kappa k sid i l, v => v = if drawn keys sid i l = some k then gPriv g (.kappa k sid i l) else gPub g (.kappa k sid i l)
  | .half k sid i l, v => v = if drawn keys sid i l = some k then gPriv g (.half k sid i l) else gPub g (.half k sid i l)
  | _, _ => True
theorem LL_ite {c : Prop} [Decidable c] {x : In p π} (h : x.Flat) :
    LL g (if c then priv x else pub x) T = .pure (if c then gPriv g x else gPub g x, T) := by
  split
  · rw [LL_priv, host_flat (z := .inl (.inr x)) h]; rfl
  · rw [LL_pub, host_flat (z := .inl (.inl x)) h]; rfl
theorem held_look (x : In p π) : ∀ r ∈ (LL g (look 3 z keys True m x) T).support, HeldL g keys z x r.1 := by
  intro r hr
  cases x <;> try trivial
  all_goals
    simp only [look, true_or, and_true, true_and] at hr
    rw [LL_ite (by trivial), PMF.mem_support_pure_iff] at hr
    subst hr; rfl
variable (g z keys) in
def readerL (m : Mem p π) : Reader z (Book p.N π × Big p π) where
  g := hostL g keys z m
  bk t := t.1
  Val _ := HeldL g keys z
  keeps _ _ _ _ _ _ h := h
  read x t r hr := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [serving, LL_map] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    refine ⟨rfl, fun k => ⟨held_look x w hw, fun v hv => ?_⟩⟩
    have := held_look x w hw
    cases x <;> first | exact k.elim | exact this.trans hv.symm
  serve x t r hr := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [serving, service_closed, LL_closed] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact hw
theorem good_move {m' : Mem p π} {s b T'} (h : Good (readerL g keys z m) enc s (b, T)) : Good (readerL g keys z m') enc s (b, T') :=
  { h with procs := fun n x e => { h.procs n x e with } }
theorem Side.moved {s s'} (h : Side keys ω m s) (e : Records.Moved g s s') : Side keys ω m s' := by
  rw [e.eq]; exact ⟨h.state, h.opened, h.fine, h.dealt⟩
variable (g wd keys) in
structure Sb (S : Party p × Bytes → Prop) (f : Full p π) (t : Book p.N π × Big p π) (u : Full p π × Big p π) : Prop where
  book : u.1.shadow.book = t.1
  heads : ∀ a ∈ t.1.signed, S a
  moved : Records.Moved g f.shadow u.1.shadow
  clash : u.1.clash = f.clash
  tabs : Tables' g wd keys u.1.shadow u.1.loose t.2 u.2
theorem over_stays {c : Sim p π α} (h : Gains c) (o : Over u.1) : ∀ r ∈ (RR g c u).support, Over r.2.1 :=
  fun r hr => le_trans o (RR_leaves (h.out _) r hr).1.1.length_le
theorem code_couples [Countable π.kem.EK] {S : Party p × Bytes → Prop} {ok : Service p.N π ⊕ In p π → Prop} {ans post} {c : Code p π α} (hc : Path ok ans post c)
    (h1 : ∀ i a, ok (.inl (.sign i a)) → S (i, a)) (h2 : ∀ x, ok (.inr x) → Honest g keys m.state x)
    (h3 : ∀ x r, Ans S (.inl x) r → ans (.inl x) r) (h4 : ∀ x r, HeldL g keys z x r → ans (.inr x) r)
    (sd : Side keys ω m f.shadow) (h : Sb g wd keys S f (m.book, T) u) :
    Coupled (fun r r' => Over r'.2.1 ∨ r.1 = r'.1 ∧ post r.1 ∧ Sb g wd keys S f r.2 r'.2) 1 0
      (lawWith (hostL g keys z m) c (m.book, T)) (RR g (trueRun z wd ω m.gifts c) u) := by
  rw [RR_trueRun]
  have ad (x) : Gains (codeHost z wd ω m.gifts x) := by cases x; exact .book _; exact .trueRead ..
  refine Path.couples_bad (Rel := Sb g wd keys S f) (Bad := fun u : Full p π × Big p π => Over u.1) (fun x u o => over_stays (ad x) o)
    (fun x t u hx h => ?_) hc h
  cases x with
  | inl x =>
    have lf := LL_still (g := g) (T := t.2) (path_service (z := z) x t.1 h.heads fun i a e => h1 i a (e ▸ hx))
    rw [hostL, serving, codeHost]
    rw [service_closed, LL_closed] at lf ⊢
    rw [RR_congr (c' := fun s => (fun y => (y.1, { s with book := y.2 })) <$> closed (service p.C True True z x t.1))
      (by rw [h.book, service_closed]), RR_closed, PMF.map_comp]
    refine Coupled.map ((coupled_supp (Coupled.refl _)).mono ?_ le_rfl le_rfl)
    rintro a _ ⟨rfl, ha, -⟩
    obtain ⟨e1, e2⟩ := lf _ ((PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩)
    exact .inr ⟨rfl, h3 _ _ e1, rfl, e2, ⟨by rw [h.moved.eq], h.moved.entries, h.moved.hashed, h.moved.listed⟩, h.clash,
      h.tabs.widen ⟨List.prefix_refl _, fun _ _ _ h => h⟩ rfl fun _ => id⟩
  | inr x =>
    rw [hostL, serving, LL_map, PMF.map_comp, codeHost, ← PMF.map_id (RR ..)]
    refine Coupled.map ((coupled_supp (rd_honest (f := u.1) ⟨.refl h.moved.listed, rfl, h.tabs⟩ (sd.moved h.moved) x (h2 x hx))).mono
      ?_ le_rfl le_rfl)
    rintro r r' ⟨o | ⟨e, a⟩, hr, -⟩
    · exact .inl o
    · exact .inr ⟨e, h4 _ _ (held_look x r hr), by rw [id, a.grown.eq]; exact h.book, h.heads, h.moved.trans a.grown.moved,
        a.clash.trans h.clash, a.tabs⟩
end Gyre.Records.Shape
