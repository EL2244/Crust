import Model.SR.BxF
import Model.SR.Rules
import Model.PL.Key
set_option linter.unusedSimpArgs false
namespace E2E.SR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {α β : Type} {x : SB K} {z : RW K}
attribute [local irreducible] unifT

structure Both (x : SB K) (z : RW K) (y : SB K) (z' : RW K) : Prop where
  same : Same y z'
  grow : Grow x y
  sound : Sound y
  used : z'.used = z.used
  w : z'.w = (z.w.1, z.w.2.1, y.1.τ, z.w.2.2.2)
  pend : y.1.pend = x.1.pend ∧ z'.x.1.pend = z.x.1.pend
  opened : y.1.opened = x.1.opened
  link : y.1.link = x.1.link
  vk : ∀ th i w ids l, .vk th i w ids l ∈ y.1.names → .vk th i w ids l ∈ x.1.names
  known : (∀ k ∈ z.known, k ∈ z'.known) ∧ ∀ k ∈ z'.known, k ∈ z.known ∨ (look x.1.opened k.1).isSome
theorem Both.refl (hs : Same x z) (so : Sound x) : Both x z x z :=
  ⟨hs, .refl x, so, rfl, by rw [hs.tau], ⟨rfl, rfl⟩, rfl, rfl, fun _ _ _ _ _ h => h, fun _ h => h, fun _ h => .inl h⟩
theorem Both.trans {y u : SB K} {z' z'' : RW K} (h : Both x z y z') (h' : Both y z' u z'') : Both x z u z'' :=
  ⟨h'.same, h.grow.trans h'.grow, h'.sound, h'.used.trans h.used, by rw [h'.w, h.w],
    ⟨h'.pend.1.trans h.pend.1, h'.pend.2.trans h.pend.2⟩, h'.opened.trans h.opened, h'.link.trans h.link,
    fun a b d e f q => h.vk a b d e f (h'.vk a b d e f q), fun k a => h'.known.1 k (h.known.1 k a),
    fun k a => (h'.known.2 k a).elim (h.known.2 k) fun q => .inr (h.opened ▸ q)⟩

theorem bx_massOm : (unifT Om).mass = 1 := by unfold unifT; exact mass_unif (List.ne_nil_of_mem (mem_univ zeroOm))
theorem runR_ret (a : β) (g : β × RW K → Rat) : (runR c (M.ret a) z).E g = g (a, z) := by
  simp only [runR, M.ret, Prog.via, Prog.run, E_map, E_pure]
theorem runR_coin {T' : M K β} {d : Dist (β × SB K)} (e : T' z.x = .coin d .ret) (g : β × RW K → Rat) :
    (runR c T' z).E g = d.E fun r => g (r.1, { z with x := r.2 }) := by
  simp only [runR, e, Prog.via, Prog.run, E_map, E_bind, E_pure]
theorem runR_gam {T' : M K β} {k : GK K} {φ : Big → β} (hr : readable k = true ∨ k ∈ z.known) (e : T' z.x = ((gam k).bind fun v => .ret (φ v)) z.x)
    (g : β × RW K → Rat) : (runR c T' z).E g = (lzG z.Γ k).E fun r => g (φ r.1, { z with Γ := r.2 }) := by
  simp only [runR, e, M.bind, gam, M.ret, Prog.bind, Prog.via, implG, if_pos hr, Prog.run, E_map, E_bind, E_pure]
theorem bx_liftV (E : Env) (cap : Caps) (d : Dist Om) (v : VSt) (L : List LSt) (b : Bytes) (τ : Table Bytes Y)
    (G : VA × VSt × Table Bytes Y × List LSt → Rat) :
    (vst E cap d (v, τ, L) (.hash b)).E G = (lazy (univ Y) τ b).E fun r => G (.y r.1, (v, (r.2, L))) :=
  PL.hash_step E (engC d) cap.run v τ L b G
theorem ist_hash (U : Setup) (cap : Caps) (E : Env) (d : Dist Om) (w : IW) (b : Bytes) (G : Ans × IW → Rat) :
    (ist U cap E d w (.hash b)).E G = (lazy (univ Y) w.2.2.1 b).E fun r => G (.y r.1, (w.1, w.2.1, r.2, w.2.2.2)) := by
  obtain ⟨W, v, τ, L⟩ := w
  simp only [ist, Prog.wrap, ctrl, E_map, Prog.E_run_map, askH, liftV, Prog.run, E_bind, bx_liftV, E_pure]
theorem runR_hash (cd nk cm sh) (b : Bytes) (g : BA K × RW K → Rat) :
    (runR c (fun x => locImpl cd nk cm sh x (.hash b)) z).E g =
      (lazy (univ Y) z.w.2.2.1 b).E fun r => g (.y r.1, { z with w := (z.w.1, z.w.2.1, r.2, z.w.2.2.2) }) := by
  simp only [runR, locImpl, M.bind, idl, idlP, Prog.bind, Prog.via, implG, fresh, List.filter_nil, List.map_nil, List.nodup_nil, true_and,
    List.not_mem_nil, false_imp_iff, implies_true, _root_.not_true, if_false, asks, Prog.run, E_map, E_bind, List.zip_nil_left,
    List.foldr_nil, ist_hash, M.ret, E_pure, List.nil_append]
  rw [E_const, bx_massOm, Rat.one_mul]

theorem Out.easy {y : SB K} {q : BQ K} {a : BA K} (o : Out x q a y) (hq : Easy q) (so : Sound x) : y.1.pend = x.1.pend ∧
    y.1.opened = x.1.opened ∧ y.1.link = x.1.link ∧ (∀ n ∈ y.1.names, isVk n = true → n ∈ x.1.names) ∧
    ((∀ b, q ≠ .hash b) → y.1.τ = x.1.τ) := by
  have sy := o.1.2 so
  have kp : Keep x y → y.1.names = x.1.names → y.1.pend = x.1.pend ∧ y.1.opened = x.1.opened ∧ y.1.link = x.1.link ∧
      (∀ n ∈ y.1.names, isVk n = true → n ∈ x.1.names) ∧ ((∀ b, q ≠ .hash b) → y.1.τ = x.1.τ) :=
    fun k e => ⟨k.2.1, k.2.2.1, k.2.2.2, fun _ h _ => e ▸ h, fun _ => k.1⟩
  have gv : ∀ n, Gives x y n → isVk n = false → y.1.pend = x.1.pend ∧ y.1.opened = x.1.opened ∧ y.1.link = x.1.link ∧
      (∀ n ∈ y.1.names, isVk n = true → n ∈ x.1.names) ∧ ((∀ b, q ≠ .hash b) → y.1.τ = x.1.τ) :=
    fun n k e => ⟨k.1.2.1, k.1.2.2.1, k.1.2.2.2, fun m h v => by
      rw [k.2] at h; exact (List.mem_append.1 h).resolve_right fun q => (by rw [List.mem_singleton.1 q, e] at v; cases v), fun _ => k.1.1⟩
  obtain ⟨_, o⟩ := o
  cases q with
  | hash b => obtain ⟨_, _, _, e⟩ := o; rw [e]; exact ⟨rfl, rfl, rfl, fun _ h _ => h, fun h => absurd rfl (h b)⟩
  | ek p => rw [o.1]; exact ⟨rfl, rfl, rfl, fun _ h _ => h, fun _ => rfl⟩
  | sum => rw [o.1]; exact ⟨rfl, rfl, rfl, fun _ h _ => h, fun _ => rfl⟩
  | tell => rw [o.1]; exact ⟨rfl, rfl, rfl, fun _ h _ => h, fun _ => rfl⟩
  | ro _ => exact kp o.1 o.2.1 | mention _ => exact kp o.1 o.2.1 | check => exact kp o.1 o.2.1 | eval => exact kp o.1 o.2.1
  | hedge _ => exact gv _ o.1 rfl
  | vkey => exact hq.elim
  | «seal» => exact hq.elim
  | derive h u =>
    obtain ⟨n, g, _, d, _⟩ := o
    refine gv n g ?_
    rcases d with d | rfl
    · cases n <;> first | rfl | cases d
    · rfl
  | enc => obtain ⟨_, n, g, _, e, _⟩ := o; exact gv n g (sy.encVk e)
  | encTo => obtain ⟨_, n, g, _, e, _⟩ := o; exact gv n g (sy.encVk e)
  | dec p ct =>
    obtain ⟨n, g, _, e, _⟩ := o
    refine gv n g ?_
    have := (e so).2; unfold decN at this; split at this
    · rename_i m hm; obtain ⟨a, _, q⟩ := sy.made m (List.mem_of_find?_eq_some hm); cases this; rw [q]; rfl
    · obtain ⟨_, _, q⟩ := Option.map_eq_some_iff.1 this; rw [← q]; rfl
  | pair =>
    obtain ⟨n, g, _, ⟨u, v, _, _, e⟩, _⟩ := o
    refine gv n g ?_
    rw [e]; split
    · rfl
    · split <;> rfl

noncomputable def addH (x : SB K) (n : KN K) (u : KCall K) (v : Big) : SB K :=
  match n with
  | .val b => ({ x.1 with ro := (.key b u, v) :: x.1.ro }, x.2)
  | n => ({ x.1 with priv := ((n, u), v) :: x.1.priv }, x.2)
theorem Same.addH (hs : Same x z) {n : KN K} {u : KCall K} (hu : hid u = true) (v : Big) (sd : u.isEcho = false ∨ isVal n = true) :
    Same (addH x n u v) { z with Γ := ((n, u), v) :: z.Γ } := by
  have ee : (SR.addH x n u v).1.early = x.1.early := by cases n <;> rfl
  have ne : ∀ m a, (n, u) ≠ (m, a) → valAt (SR.addH x n u v).1 m a = valAt x.1 m a := fun m a e => by
    cases n <;> cases m <;> first | rfl | exact bx_ne fun q => e (by cases q; rfl) | exact bx_ne fun q => by cases q
  have g : ∀ m a, hid a = true → look (((n, u), v) :: z.Γ) (m, a) = seenAt (SR.addH x n u v).1 m a := fun m a ha => by
    by_cases e : (n, u) = (m, a)
    · cases e; rw [bx_self, seenAt, show valAt (SR.addH x n u v).1 n u = some v by cases n <;> exact bx_self]; rfl
    · rw [bx_ne e, hs.gamE m a ha, seenAt, seenAt, ne m a e, ee]
  have g2 : ∀ m a, (look (SR.addH x n u v).1.early (m, a)).isSome →
      a.isEcho = true ∧ isVal m = false ∧ look (SR.addH x n u v).1.priv (m, a) = none := fun m a h => by
    obtain ⟨b1, b2, b3⟩ := hs.early m a (ee ▸ h)
    refine ⟨b1, b2, ?_⟩
    rw [← valAt_sec _ b2, ne m a fun e => (by cases e; rw [b1, b2] at sd; rcases sd with q | q <;> cases q), valAt_sec _ b2]; exact b3
  have r := hs.rest
  cases n <;> exact ⟨hs.tau, r.trans (by simp [SR.addH, List.filter_cons, hu, hidC]), hs.pend, hs.fail, g, g2⟩
/-- A tag is made, or tested before it is made. -/
theorem Same.made (hs : Same x z) {n : KN K} {u : KCall K} (hu : u.isEcho = true) (hv : isVal n = false) (v : Big) {t Γ : GT K}
    (t1 : look t (n, u) = none) (t2 : ∀ a, a ≠ (n, u) → look t a = look x.1.early a)
    (g1 : look Γ (n, u) = some v) (g2 : ∀ a, a ≠ (n, u) → look Γ a = look z.Γ a) :
    Same ({ x.1 with priv := ((n, u), v) :: x.1.priv, early := t }, x.2) { z with Γ := Γ } := by
  refine ⟨hs.tau, hs.rest.trans (by simp [List.filter_cons, echo_hid hu]), hs.pend, hs.fail, fun m a ha => ?_, fun m a h => ?_⟩
  · by_cases e : (m, a) = (n, u)
    · cases e; rw [seen_sec _ hv]; dsimp only; rw [g1, bx_self]; rfl
    · have : valAt { x.1 with priv := ((n, u), v) :: x.1.priv, early := t } m a = valAt x.1 m a := by
        cases m <;> first | rfl | exact bx_ne (Ne.symm e)
      unfold seenAt; rw [this]; dsimp only; rw [g2 _ e, t2 _ e]; exact hs.gamE m a ha
  · have e : (m, a) ≠ (n, u) := fun e => by dsimp only at h; rw [e, t1] at h; cases h
    obtain ⟨b1, b2, b3⟩ := hs.early m a (by rw [← t2 _ e]; exact h)
    exact ⟨b1, b2, (bx_ne (Ne.symm e)).trans b3⟩
theorem Same.tried (hs : Same x z) {n : KN K} {u : KCall K} (hu : u.isEcho = true) (hv : isVal n = false)
    (hp : look x.1.priv (n, u) = none) (v : Big) :
    Same ({ x.1 with early := ((n, u), v) :: x.1.early }, x.2) { z with Γ := ((n, u), v) :: z.Γ } := by
  refine ⟨hs.tau, hs.rest, hs.pend, hs.fail, fun m a ha => ?_, fun m a h => ?_⟩
  · by_cases e : (n, u) = (m, a)
    · cases e; rw [seen_sec _ hv]; dsimp only; rw [hp, bx_self, bx_self]; rfl
    · have : valAt { x.1 with early := ((n, u), v) :: x.1.early } m a = valAt x.1 m a := by cases m <;> rfl
      unfold seenAt; rw [this]; dsimp only; rw [bx_ne e, bx_ne e]; exact hs.gamE m a ha
  · by_cases e : (n, u) = (m, a)
    · cases e; exact ⟨hu, hv, hp⟩
    · exact hs.early m a (by dsimp only at h; rwa [bx_ne e] at h)
theorem lz_law (Γ : GT K) (k : GK K) (F : Big × GT K → Rat) : (lzG Γ k).E F = match look Γ k with
    | some v => F (v, Γ) | none => (unifT Big).E fun v => F (v, (k, v) :: Γ) := by
  cases e : look Γ k with
  | some v => exact E_lazy_some e F
  | none => unfold unifT; exact E_lazy_none e F

end E2E.SR
