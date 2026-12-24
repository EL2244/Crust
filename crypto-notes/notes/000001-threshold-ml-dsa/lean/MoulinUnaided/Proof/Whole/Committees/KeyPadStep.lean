import MoulinUnaided.Proof.Whole.Committees.KeyPadDraw
open _root_.Common Common.Coin Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pads
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {α β γ : Type} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight}
variable {H : Bytes → Out} {K : Kem} {f : Prf G T} {sk pk : Host N → Bytes} {tab : Slot N → Bytes}

variable (g) in
def Close (o o' : β × Ground B N) : Prop := g.lost o'.2.1.2 ∨ o.1 = o'.1 ∧ Near o.2 o'.2
variable (g H K f sk tab) in
def Meets (p p' : Lay B N β) (w w' : Ground B N) : Prop :=
  Couples (ground H K f sk tab false p w) (ground H K f sk tab false p' w') (Close g)
theorem Meets.sim {q : Prop} {p p' : Lay B N β} {w w'} (h : Sim H K f sk tab q Eq p p') (hw : Near w w') :
    Meets g H K f sk tab p p' w w' := (h w w' hw).mono fun _ _ h => .inr ⟨h.1, h.2.1⟩
theorem Meets.lost (hL : Lawful' H g) {p p' : Lay B N β} {w w' : Ground B N} (hw : g.lost w'.1.2) :
    Meets g H K f sk tab p p' w w' := couples_all fun _ o ho => .inl (lost_ground hL false p' hw o ho)
theorem Meets.bind {p p' : Lay B N β} {k k' : β → Lay B N γ} {w w'} (h : Sim H K f sk tab True Eq p p') (hw : Near w w')
    (hk : ∀ b v v', Near v v' → Hold w v → Meets g H K f sk tab (k b) (k' b) v v') :
    Meets g H K f sk tab (p >>= k) (p' >>= k') w w' := by
  unfold Meets; rw [ground_bind, ground_bind]
  exact (h w w' hw).bind fun o o' ho => ho.1 ▸ hk _ _ _ ho.2.1 (ho.2.2 trivial)
theorem Meets.mute {p : Lay B N β} {k : β → Lay B N γ} {p' : Lay B N γ} {w w'} (h : Makes Mute p) (hw : Near w w')
    (hk : ∀ b v v', Near v v' → Hold w v → Meets g H K f sk tab (k b) p' v v') : Meets g H K f sk tab (p >>= k) p' w w' := by
  unfold Meets; rw [ground_bind, ← pure_bind () fun _ => p', ground_bind]
  exact (Sim.mute (q := True) h w w' hw).bind fun o o' ho => hk _ _ _ ho.2.1 (ho.2.2 trivial)

theorem adds_sim (x : B.Q) (a : Aim G T) (e : Given G) (u : Notes N T) (r : B.R x) {done : Done T}
    (h₁ : ∀ no, done ≠ .gated no) (h₂ : ∀ n d, done ≠ .wave n d) :
    Sim H K f sk tab False Eq (adds K true tab x a e u r done) (adds K false tab x a e u r done) := by
  cases done with
  | gated no => exact (h₁ no rfl).elim
  | wave n d => exact (h₂ n d rfl).elim
  | echo n d y =>
    cases h : u.rid a.run with
    | none => simp only [adds, h]; exact .pure rfl
    | some rid =>
      simp only [adds, h, if_true, Bool.false_eq_true, if_false]
      refine Sim.same (Sim.plain (Makes.family fun _ => Makes.ite (Makes.call id) trivial)) fun tags => ?_
      exact Sim.same (Sim.family fun _ => Sim.ite (Sim.same (Sim.sealed _ _ _) fun _ => Sim.same (Sim.plain (Makes.call id))
        fun _ => Sim.pure rfl) (Sim.pure rfl)) fun _ => Sim.pure rfl
  | _ => exact .pure rfl

def Apart (t : Moulin.Engine.Task G) (u : Notes N T) (v : Vault N T) (r : T.Sid) : Prop := ∃ κ : Party G → Party G → Known G T,
  (∀ a b, Both t.old a b → v.key (u.key (.inl r) a b) = .inr (κ a b)) ∧
  ∀ a b a' b', Both t.old a b → Both t.old a' b' → κ a b = κ a' b' → (a, b) = (a', b')
variable (g) in
structure Facts (x : B.Q) (a : Aim G T) (u : Notes N T) (w : Ground B N) : Prop where
  good : g.Good w.1
  aims : g.Aims w.1 x (some a)
  rid : u.rid a.run = g.rid w.1 a.run
  gate : ∀ d y, a.step = .test (.inl .final) d y → ∀ r ∈ u.rid a.run, Apart a.task u w.2.1 r
  wave : a.step ≠ .start → ∀ r ∈ u.rid a.run, g.passed w.1 r → Apart a.task u w.2.1 r
  pads : ∀ k r, ¬ g.passed w.1 r → w.2.2 (.named k (.pad r)) = none ∧ w.2.2 (.named k (.share r)) = none
  waves : ∀ k n d, g.stored w.1 n d = none → w.2.2 (.named k (.request n d)) = none
  stored : ∀ n d, ∀ π ∈ g.stored w.1 n d, ∃ t r, g.root w.1 d = some (t, r) ∧ ∀ a b, Both t.old a b →
    ∃ k, w.2.1.key (u.key (.inl r) a b) = .inr k ∧ w.2.2 (.named k (.request n d)) = some (π a b)
theorem Facts.hold {x : B.Q} {a : Aim G T} {u : Notes N T} {w w' : Ground B N} (h : Facts g x a u w) (hw : Hold w w') :
    Facts g x a u w' := by
  obtain ⟨z, ⟨ks, sn, l, ho⟩, F⟩ := w
  obtain ⟨_, ⟨_, sn', l', ho'⟩, F'⟩ := w'
  obtain ⟨rfl, rfl, hF⟩ := hw
  refine ⟨h.good, h.aims, h.rid, h.gate, h.wave, fun k r hr => ?_, fun k n d hs => ?_, fun n d π hπ => ?_⟩
  · exact ⟨(hF _ (by trivial)).trans (h.pads k r hr).1, (hF _ (by trivial)).trans (h.pads k r hr).2⟩
  · exact (hF _ (by trivial)).trans (h.waves k n d hs)
  · obtain ⟨t, r, h₁, h₂⟩ := h.stored n d π hπ
    exact ⟨t, r, h₁, fun a b hab => (h₂ a b hab).imp fun k hk => ⟨hk.1, (hF _ (by trivial)).trans hk.2⟩⟩
theorem ground_go (x : B.Q) (y : Dealt) (k : B.R x × Done T → Lay B N β) (w : Ground B N) :
    ground H K f sk tab false (Coin.call (Low.go x y) >>= k) w =
      (B.goes B.below H x y w.1).bind fun o => ground H K f sk tab false (k o.1) (o.2, w.2) := by
  rw [Shared.Circuit.call_bind, ground_ask]
  simp only [server, lawM_map, Net.goes, PMF.bind_map]
  rfl
theorem refit_couple {x : B.Q} {t : Moulin.Engine.Task G} {n : Option (Fin 4)} {D} {p : Lay B N (Party G → Party G → Streams T n)} {q}
    {o : (B.R x × Done T) × B.sight.St} {v v' : Vault N T} {F F' : Table N T} (out : B.R x → β) (hw : Near (B := B) (o.2, v, F) (o.2, v', F'))
    (hp : Draws H K f sk tab o.2 v F D p q) (hD : ∀ y ∈ D, Watched y ∧ F y = none) {μ : PMF ((B.R x × Done T) × B.sight.St)}
    (hq : Couples (distM H q) μ fun π o' => B.sight.fitted x t n π o = o') {k : _ → PMF (β × Ground B N)}
    (hk : ∀ π, let o' := B.sight.fitted x t n π o; k o' = .pure (out o'.1.1, o'.2, v', F')) :
    Couples (ground H K f sk tab false (p >>= fun π => out <$> Coin.call (Low.refit x t n π o.1.1)) (o.2, v, F))
      (μ.bind k) (Close g) := by
  intro a a' ha
  rw [ground_bind, mean_bind, mean_bind]
  refine (hp F (fun y hy => (hD y hy).2) (fun _ _ => rfl) _
    (fun π => let o' := B.sight.fitted x t n π o; a' (out o'.1.1, o'.2, v', F')) ?_).trans (hq _ _ ?_)
  · rintro ⟨π, _, _, F₁⟩ _ ⟨rfl, rfl, rfl, h⟩
    rw [ground_map, ground_call, mean_map]
    refine (mean_pure _ _).trans_le (ha _ _ (.inr ⟨rfl, rfl, hw.keys, hw.sent, hw.host, fun y hy => ?_⟩))
    exact (h y fun hy' => hy (hD y hy').1).trans (hw.off y hy)
  · rintro π _ rfl; rw [hk π, mean_pure]
theorem flat_fitted (hL : Lawful' H g) (x : B.Q) (t : Moulin.Engine.Task G) (n : Option (Fin 4)) (o) (d : Streams T n) {q : M (Streams T n)}
    (hq : distM H q = Common.unif _) : Couples (distM H (family fun a => family fun b => if Both t.old a b then q else pure d))
      ((Common.unif _).map (B.sight.fitted x t n · o)) fun π o' => B.sight.fitted x t n π o = o' := by
  rw [lawM_cut t.old d hq]
  refine (couples_same _).map ?_
  rintro π _ ⟨rfl, -⟩
  exact hL.reads x t n _ _ o fun a b h₁ h₂ h₃ => if_pos ⟨h₁, h₂, h₃⟩
theorem keep_key (u : Notes N T) (no : ℕ) (new) (r : T.Sid) (a b) : (u.keep (.inr no) new).key (.inl r) a b = u.key (.inl r) a b := by
  simp [Notes.key, Notes.keep]
theorem draws_gate {z : B.sight.St} {v : Vault N T} {F : Table N T} {h : ℕ} {k : Known G T} (hk : v.key h = .inr k) (r : T.Sid) :
    Draws H K f sk tab z v F {.named k (.pad r), .named k (.share r)}
      (do pure (← svc (.eval h (.pad r)), ← svc (.eval h (.share r))) : Lay B N (Streams T none))
      (do pure (← Coin.unif T.Pad, ← Coin.unif T.Share)) :=
  ((Draws.fresh (x := .pad r) hk trivial).bind (fun a => (Draws.fresh (x := .share r) hk trivial).map (a, ·)) (by simp)).mono
    (by rintro _ (rfl | rfl) <;> simp)
theorem lawM_gate : distM H (do pure (← Coin.unif T.Pad, ← Coin.unif T.Share)) = Common.unif (Streams T none) := by
  rw [lawM_bind, lawM_unif]
  refine .trans ?_ ((flat_prod (α := T.Pad) (β := T.Share)).symm.trans (by congr 1))
  exact congrArg _ (funext fun a => (lawM_map H _ _).trans (by rw [lawM_unif]))
section
variable (hL : Lawful' H g) {x : B.Q} {a : Aim G T} (e : Given G) {u : Notes N T} {z z' : B.sight.St} {v v' : Vault N T} {F F' : Table N T}
  {y : Dealt} {r : B.R x} (h : Facts g x a u (z, v, F)) (near : Near (B := B) (z', v, F) (z', v', F'))
def Added (g : Ghost B.sight) (K : Kem) (f : Prf G T) (sk : Host N → Bytes) (tab : Slot N → Bytes) (a : Aim G T) (e : Given G)
    (u : Notes N T) (z : B.sight.St) (v v' : Vault N T) (F F' : Table N T) (o : (B.R x × Done T) × B.sight.St) : Prop :=
  Couples (ground H K f sk tab false (adds K true tab x a e u o.1.1 o.1.2) (o.2, v, F))
    (((g.drew z o.1.2).elim (.pure o) fun n => (Common.unif _).map (B.sight.fitted x a.task n · o)).bind fun o' =>
      ground H K f sk tab false (adds K false tab x a e u o'.1.1 o'.1.2) (o'.2, v', F')) (Close g)
include hL h near
theorem after_gated {no} (hW : g.Went z (some a) (.gated no) z') (hr : ∀ n d y, a.step = .test n d y → (u.rid a.run).isSome) :
    Added (H := H) g K f sk tab a e u z v v' F F' ((r, .gated no), z') := by
  obtain ⟨_, ⟨⟩, ⟨d, y, hs⟩, hp⟩ := hW.gated no rfl
  obtain ⟨rid, hrid⟩ := Option.isSome_iff_exists.1 (hr _ _ _ hs)
  unfold Added
  obtain ⟨κ, hκ, hκ'⟩ := h.gate d y hs rid hrid
  have hF := fun k => h.pads k rid (hp rid (h.rid ▸ hrid)).1
  simp only [Ghost.drew, Option.elim]
  conv => arg 1; simp only [adds, hrid, not_true, if_false]
  refine refit_couple (o := ((r, .gated no), z')) _ near (Draws.pairs _ (fun a b hab => draws_gate
    ((congrArg v.key (keep_key u no _ rid a b)).trans (hκ a b hab)) rid)
    fun a b a' b' h₁ h₂ hne => ?_) ?_ (flat_fitted hL x a.task none _ _ lawM_gate) fun π => ?_
  · have : κ a b ≠ κ a' b' := fun e => hne (hκ' a b a' b' h₁ h₂ e)
    simp [this.symm]
  · rintro _ ⟨a, b, -, rfl | rfl⟩
    exacts [⟨trivial, (hF _).1⟩, ⟨trivial, (hF _).2⟩]
  · simp only [Sight.fitted, adds, hrid, Bool.false_eq_true, not_false_eq_true, if_true]; rfl
theorem after_wave {n d} (hW : g.Went z (some a) (.wave n d) z') (ho : ((r, .wave n d), z') ∈ (B.goes B.below H x y z).support)
    (hl : ¬ g.lost z'.2) : Added (H := H) g K f sk tab a e u z v v' F F' ((r, .wave n d), z') := by
  obtain ⟨_, ⟨⟩, hs, rid, hrid, hroot, hp⟩ := hW.wave n d rfl
  replace hrid : u.rid a.run = some rid := h.rid.trans hrid
  have last (π) : let o' := B.sight.fitted x a.task (some n) π ((r, .wave n d), z')
      ground H K f sk tab false (adds K false tab x a e u o'.1.1 o'.1.2) (o'.2, v', F') =
        .pure ((some (o'.1.1, {}), u), o'.2, v', F') := by
    simp only [Sight.fitted, adds, hrid, Bool.false_eq_true, not_false_eq_true, if_true]; rfl
  unfold Added
  conv => arg 1; simp only [adds, hrid, not_true, if_false]
  cases hst : g.stored z n d with
  | none =>
    obtain ⟨κ, hκ, hκ'⟩ := h.wave (fun e => by simp [e] at hs) rid hrid hp
    simp only [Ghost.drew, hst, if_true, Option.elim]
    refine refit_couple (o := ((r, .wave n d), z')) _ near (Draws.pairs _ (fun a b hab =>
      Draws.fresh (x := .request n d) (hκ a b hab) trivial) fun a b a' b' h₁ h₂ hne => ?_) ?_
      (flat_fitted hL x a.task (some n) _ _ ((lawM_unif H _).trans (by congr 1))) last
    · have : κ a b ≠ κ a' b' := fun e => hne (hκ' a b a' b' h₁ h₂ e)
      simp [this]
    · rintro _ ⟨a, b, -, rfl⟩
      exact ⟨trivial, h.waves _ n d hst⟩
  | some π₀ =>
    obtain ⟨t, rid', hroot', hκ⟩ := h.stored n d π₀ hst
    obtain ⟨rfl, rfl⟩ : a.task = t ∧ rid = rid' := by simpa using hroot.symm.trans (hW.root _ _ hroot')
    simp only [Ghost.drew, hst, reduceCtorEq, if_false, Option.elim]
    have hp := Draws.pairs (B := B) (H := H) (K := K) (f := f) (sk := sk) (tab := tab) (z := z') (v := v) (F₀ := F)
      (D := fun _ _ => ∅) (q := fun a b => pure (π₀ a b)) (p := fun a b => svc (.eval (u.key (.inl rid) a b) (.request n d))) (Classical.arbitrary _)
      (fun a b hab => (hκ a b hab).elim fun k hk => Draws.known (x := .request n d) hk.1 trivial hk.2) fun _ _ _ _ _ _ _ => by simp
    refine refit_couple (n := some n) (o := ((r, .wave n d), z')) _ near hp (fun _ ⟨_, _, _, h⟩ => h.elim) ?_ last
    intro c c' hc
    rw [mean_pure]
    refine mean_le _ fun π hπ => hc _ _ ((hL.stores x y z a h.good h.aims _ ho hl n d rfl π).2 π₀ hst fun a b h₁ h₂ h₃ => ?_)
    rw [lawM_eq, mem_support_family] at hπ
    have := (mem_support_family _).1 (hπ a) b
    rwa [if_pos ⟨h₁, h₂, h₃⟩, lawOf_pure, PMF.mem_support_pure_iff] at this
end
theorem go_adds (hL : Lawful' H g) {x : B.Q} {a : Aim G T} (e : Given G) {u : Notes N T} {w w' : Ground B N} (y : Dealt)
    (h : Facts g x a u w) (hw : Near w w') (hr : ∀ n d y, a.step = .test n d y → (u.rid a.run).isSome) :
    Meets g H K f sk tab (Coin.call (Low.go x y) >>= fun r => adds K true tab x a e u r.1 r.2)
      (Coin.call (Low.go x y) >>= fun r => adds K false tab x a e u r.1 r.2) w w' := by
  obtain ⟨z, v, F⟩ := w
  obtain ⟨_, v', F'⟩ := w'
  obtain rfl : z = _ := hw.st
  unfold Meets
  rw [ground_go, ground_go]
  conv => arg 2; rw [hL.fresh x y z a h.good h.aims, PMF.bind_bind]
  refine (couples_same _).bind ?_
  rintro o _ ⟨rfl, ho⟩
  have near : Near (B := B) (o.2, v, F) (o.2, v', F') := ⟨rfl, hw.keys, hw.sent, hw.host, hw.off⟩
  by_cases hl : g.lost o.2.2
  · refine couples_all fun _ b hb => .inl ?_
    obtain ⟨o', ho', hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
    refine lost_ground hL false _ ?_ b hb
    cases hd : g.drew z o.1.2 with
    | none => rw [hd] at ho'; rw [(PMF.mem_support_pure_iff _ _).1 ho']; exact hl
    | some n => rw [hd] at ho'; obtain ⟨π, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'; exact hL.stays' _ _ _ _ _ _ hl
  have hW := (hL.go x y z _ h.good h.aims o ho).resolve_left hl
  obtain ⟨⟨r, done⟩, z'⟩ := o
  cases done with
  | gated no => exact after_gated hL e h near hW hr
  | wave n d => exact after_wave hL e h near hW ho hl
  | _ =>
    simp only [Ghost.drew, Option.elim, PMF.pure_bind]
    exact Meets.sim (adds_sim x a e u r (by simp) (by simp)) near
end MoulinUnaided.Whole.Pairwise.OnHosts.Pads
