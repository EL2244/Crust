import Rime.Estimates.Repair.Proof.MoveClashColl
import Rime.Estimates.Repair.Proof.MoveClashStep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop Rime.Estimates.Recorded
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps] {α β : Type}

theorem map_bind' {Q γ δ ε : Type} {R : Q → Type} (f : δ → ε) (p : Prog Q R γ) (k : γ → Prog Q R δ) :
    f <$> (p >>= k) = p >>= fun a => f <$> k a := Law.bind_assoc p k _
theorem serve_bind' {Q Q' γ δ σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog Q R γ) (k : γ → Prog Q R δ) (s : σ) : (p >>= k).serve h s = p.serve h s >>= fun r => (k r.1).serve h r.2 :=
  Law.serve_bind p k s
def wrap (p : Mid T (α × Over G)) (st : Still.State T) (L : Seen (V3 T)) : Prog (Z3 T) (V3 T) (α × St' T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (((fun r : (α × Over G) × Still.State T => (r.1.1, r.1.2, r.2)) <$>
    p.serve down st).serve (logger watch) L)
theorem wrap_bind (pre : Mid T β) (cont : β → Mid T (α × Over G)) (st : Still.State T) (L : Seen (V3 T)) :
    wrap (pre >>= cont) st L = (pre.serve down st).serve (logger watch) L >>= fun a => wrap (cont a.1.1) a.1.2 a.2 := by
  simp only [wrap]
  rw [serve_bind', map_bind', serve_bind', map_bind']
theorem ends_wrap {p : Mid T (α × Over G)} {g : Tab3 T} {st : Still.State T} {L : Seen (V3 T)} {Q : Over G → Prop}
    (h : LeavesG (gs g) (fun b => Q b.2) p) (hq : ∀ o' st' new, Q o' → Vals g new → Inv g ((o', st'), new ++ L)) :
    Ends g (wrap p st L) (fun r => Inv g r.2) := by
  intro r hr
  unfold wrap at hr
  rw [fixed_map, PMF.support_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  obtain ⟨h1, new, e, v⟩ := logged_support g watch hr'
  rw [fixed_map, PMF.support_map] at h1
  obtain ⟨r'', hr'', e2⟩ := h1
  have q := h.support g (fun _ => rfl) st r'' hr''
  show Inv g ((r'.1.2.1, r'.1.2.2), r'.2)
  rw [← e2, e]; exact hq _ _ _ q v
theorem Inv.withLost {g : Tab3 T} {o : Over G} {st st' : Still.State T} {L new : Seen (V3 T)} (i : Inv g ((o, st), L))
    (v : Vals g new) (ap : ¬ Hop.Apart mark (new ++ L)) : Inv g (({ o with lost := true }, st'), new ++ L) := by
  have i' := i.grow (o' := o) (st' := st') (keep5_refl o) v
  exact ⟨i'.vals, i'.none, i'.near, i'.far, i'.away, fun _ => ap⟩
theorem Inv.withNear {g : Tab3 T} {o : Over G} {st : Still.State T} {L : Seen (V3 T)} (i : Inv g ((o, st), L))
    {p : Description G} {gid V : Dig} {P : Public G} (hp : o.params = some p)
    (e : gid = val g (.group (val g (.description p)) V (val g (.publicValues P)))) (m1 : pt (.description p) ∈ L.map (·.1))
    (m2 : pt (.publicValues P) ∈ L.map (·.1)) (m3 : pt (.group (val g (.description p)) V (val g (.publicValues P))) ∈ L.map (·.1))
    (st' : Still.State T) : Inv g (({ o with near := (gid, P) :: o.near }, st'), L) := by
  refine ⟨i.vals, fun h => (by rw [hp] at h; cases h), fun y hy => ?_, i.far, i.away, i.lost⟩
  rcases List.mem_cons.1 hy with h | h
  · subst h; exact ⟨p, V, hp, e, m1, m2, m3⟩
  · exact i.near y h
theorem mem_log (g : Tab3 T) {P : Prog (Z3 T) (V3 T) β} {x : Point G} (hx : watch (pt (T := T) x) = true)
    (m : pt x ∈ asked g P) (L : Seen (V3 T)) :
    pt x ∈ ((((asked g P).filter watch).map (fun z => (⟨z, g z⟩ : (z : Z3 T) × V3 T z))) ++ L).map (·.1) := by
  rw [List.map_append, List.map_map]
  exact List.mem_append_left _ (List.mem_map.2 ⟨pt x, List.mem_filter.2 ⟨m, hx⟩, rfl⟩)
theorem vals_log (g : Tab3 T) (l : List (Z3 T)) : Vals g (l.map (fun z => (⟨z, g z⟩ : (z : Z3 T) × V3 T z))) := by
  intro e he; obtain ⟨z, -, rfl⟩ := List.mem_map.1 he; rfl
abbrev ckP (p : Description G) (r : RecoveryData G) (st : Still.State T) : Prog (Z3 T) (V3 T) (Option (Group G) × Still.State T) :=
  (text (.inr 0) (check p r) : Mid T _).serve down st
def CheckFact (g : Tab3 T) (p : Description G) (r : RecoveryData G) (st : Still.State T) : Prop :=
  NoDraw (ckP p r st) ∧ (Hop.eval g (ckP p r st)).2 = st ∧ ∀ gr, (Hop.eval g (ckP p r st)).1 = some gr →
    gr.gid = val g (.group (val g (.description p)) r.view (val g (.publicValues r.publicValues))) ∧ pt (.description p) ∈ asked g (ckP p r st) ∧
    pt (.publicValues r.publicValues) ∈ asked g (ckP p r st) ∧ pt (.group (val g (.description p)) r.view (val g (.publicValues r.publicValues))) ∈ asked g (ckP p r st)
theorem checked_inv (g : Tab3 T) {o : Over G} {st : Still.State T} {L : Seen (V3 T)} (i : Inv g ((o, st), L))
    (hl : o.lost = false) (r : RecoveryData G) (no : α) {f : Dig → Over G → Mid T (α × Over G)}
    (hf : ∀ gid s', LeavesG (gs g) (fun b => Keep5 s' b.2) (f gid s')) (hc : ∀ p, o.params = some p → CheckFact g p r st) :
    Ends g (wrap (checked 1 o r no f) st L) (fun r => Inv g r.2) := by
  unfold checked
  rw [wrap_bind]
  intro res hres
  rw [fixed_bind, PMF.mem_support_bind_iff] at hres
  obtain ⟨a, ha, hres⟩ := hres
  cases hp : o.params with
  | none =>
    rw [hp] at ha
    have e : a = ((none, st), L) := (PMF.mem_support_pure_iff ..).1 ha
    subst e
    have e' : res = (no, (o, st), L) := (PMF.mem_support_pure_iff ..).1 hres
    subst e'; exact i
  | some p =>
    obtain ⟨nd, est, hgr⟩ := hc p hp
    rw [hp] at ha
    change a ∈ (fixed g ((ckP p r st).serve (logger watch) L)).support at ha
    rw [logged_eval g watch nd, PMF.mem_support_pure_iff] at ha
    subst ha
    have vN := vals_log g ((asked g (ckP p r st)).filter watch)
    have vNL : Vals g (((asked g (ckP p r st)).filter watch).map (fun z => (⟨z, g z⟩ : (z : Z3 T) × V3 T z)) ++ L) :=
      fun e he => (List.mem_append.1 he).elim (vN e) (i.vals e)
    have sub {z : Z3 T} (h : z ∈ L.map (·.1)) :
        z ∈ ((((asked g (ckP p r st)).filter watch).map (fun z => (⟨z, g z⟩ : (z : Z3 T) × V3 T z))) ++ L).map (·.1) := by
      rw [List.map_append]; exact List.mem_append_right _ h
    rcases hE : Hop.eval g (ckP p r st) with ⟨ores, st1⟩
    rw [hE] at est hgr hres
    simp only at est hres
    subst est
    cases ores with
    | none =>
      have e' : res = (no, (o, st1), _) := (PMF.mem_support_pure_iff ..).1 hres
      subst e'; exact i.grow (keep5_refl o) vN
    | some gr =>
      obtain ⟨egid, m1, m2, m3⟩ := hgr gr rfl
      simp only at hres
      by_cases hcond : gr.gid ∈ o.far ∨ ∃ y ∈ o.near, y.1 = gr.gid ∧ y.2 ≠ r.publicValues
      · rw [if_pos ⟨le_rfl, hcond⟩] at hres
        have e' : res = (no, ({ o with lost := true }, st1), _) := (PMF.mem_support_pure_iff ..).1 hres
        subst e'
        refine i.withLost vN ?_
        rcases hcond with hfar | ⟨y, hy, hy1, hy2⟩
        · obtain ⟨z, V', pub, e, n1, n2, n3⟩ := i.far gr.gid hfar
          have hz : z ≠ .inl p := fun ez => i.away p (n3 p ez) hp
          exact clash_far vNL (mem_log g rfl m1 L) (mem_log g rfl m3 L) (sub n1) (sub n2) hz (egid.symm.trans e)
        · obtain ⟨p0, V0, hp0, e0, k1, k2, k3⟩ := i.near y hy
          rw [hp] at hp0; cases hp0
          exact clash_near vNL (mem_log g rfl m2 L) (mem_log g rfl m3 L) (sub k2) (sub k3) (fun e => hy2 e.symm)
            (egid.symm.trans (hy1.symm.trans e0))
      · rw [if_neg (fun h => hcond h.2)] at hres
        have i1 := (i.grow (o' := o) (st' := st1) (keep5_refl o) vN).withNear hp egid (mem_log g rfl m1 L)
          (mem_log g rfl m2 L) (mem_log g rfl m3 L) st1
        exact ends_wrap (Q := Keep5 _) (hf _ _) (fun o' st' new q v => i1.grow q v) res hres
end Rime.Estimates.Repair.Moves.Clash
