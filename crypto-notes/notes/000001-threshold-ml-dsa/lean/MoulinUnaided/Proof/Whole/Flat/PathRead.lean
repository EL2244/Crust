import MoulinUnaided.Proof.Shared.LinkWitLift
import MoulinUnaided.Proof.Whole.Flat.PathLift
import MoulinUnaided.Proof.Whole.Flat.PathOverStill
import MoulinUnaided.Proof.Whole.Flat.Share
open Common Common.Hop Moulin.Proof MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Lines.Wit.Play
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open Moulin.Proof.Late.Wit (E W T Board inside zero empty task)
open MoulinUnaided.Whole.Parts.Link.Wit (late Beside)
open MoulinUnaided.Whole.Committees.Wit (hosts)
open MoulinUnaided.Whole.DigestLayer.Lines.Even (Site Level Begins)
open _root_.Common (Tab lazyT Agrees ofCoins)
open _root_.Common (Nothing)
variable {G : Box.Setup} {α : Type} {π : Plan G α} {g₀ : List (Option (ℕ × Piece × ℕ))} {x : π.Old} {y : Spot π.s π.k π.last}
  {z : (W G).K.σ} {X : Board (late π.link)}

theorem Three.shape (B : Three π g₀ x y) : ∃ x' born u', Beside π.link π.last π.str g₀ x x' ∧
    y.1 = (π.taken, π.d, u', π.site.up born x'.2.2) ∧ lower y.1 = x'.2.2.2.1.2 ∧
    ∃ c, Lines.Even.Alike π.site π.L π.H (G.on π.ρ) c x'.2.1 u' := by
  obtain ⟨x', _, b, ⟨born, u', -, -, rfl, A⟩, e, -⟩ := B
  exact ⟨x', born, u', b, e, by rw [e]; exact congrArg Prod.snd (π.site.rows_at _ _), _, A⟩
theorem Three.inner (B : Three π g₀ (π.at z X) y) : Wit.inner y.1 = Late.Wit.inside z := by
  obtain ⟨x', _, _, b, -, e, -⟩ := B.shape
  rw [Wit.inner, e]
  exact b.inner
theorem Three.regrow {g₁} (B : Three π g₀ x y) (e : g₁ <+: (ledger y.1).gates) : Three π g₁ x y := by
  obtain ⟨x', t, b, ⟨born, u', h1, h2, rfl, A⟩, e₁, q⟩ := B
  refine ⟨x', _, b.regrow ?_, ⟨born, u', h1, h2, rfl, A⟩, e₁, q⟩
  rwa [ledger, show lower y.1 = x'.2.2.2.1.2 by rw [e₁]; exact congrArg Prod.snd (π.site.rows_at _ _)] at e
theorem Three.clean (B : Three π g₀ (π.at z X) y) (h : ¬ Moulin.Proof.Ring.Flagged (k := late π.link) (last := Late.Wit.idle) (π.at z X)) :
    Clean y.1 := by
  obtain ⟨x', born, u', b, e, -⟩ := B.shape
  have f := not_or.1 (mt b.flagged.1 h)
  have other {l} (ne : l ≠ π.l) : ((π.site.rows born x'.2.2.2.1).2.lines l).1 = .empty :=
    (ne (Fin.fin_one_eq_zero l)).elim
  rw [e]
  refine ⟨Bool.eq_false_iff.2 f.1, ?_, fun l => ?_⟩
  · rintro ⟨a, a', N, ne, ⟨y, hy, -⟩, y', hy', -⟩
    by_cases c : a = π.l
    · exact absurd (other (c ▸ ne.symm) ▸ hy' : y' ∈ DigestLayer.Book.empty.names) List.not_mem_nil
    · exact absurd (other c ▸ hy : y ∈ DigestLayer.Book.empty.names) List.not_mem_nil
  · show ¬ ((π.site.rows born x'.2.2.2.1).2.lines l).1.Lost _ _
    by_cases c : l = π.l
    · subst c
      rw [show ((π.site.rows born x'.2.2.2.1).2.lines π.l).1 = x'.2.2.2.1.1 from congrArg Prod.fst (π.site.rows_at _ _)]
      exact mt (Lines.lost_on _ (π.site.S π.l) _).2 f.2
    · rw [other c]
      rintro (l | ⟨_, ⟨⟩, -⟩ | ⟨_, ⟨⟩, -⟩ | ⟨_, ⟨⟩, -⟩)
      exact l List.nodup_nil
theorem stores_over {y' g₁ key} (h : Link.Wit.Stores (k := π.link) (last := π.last) y' key) (B' : Beside π.link π.last π.str g₁ (π.at z X) y'.1)
    (f : y'.2 (Link.Wit.expand key) = some (π.OK (.a key.rho))) (B : Three π g₀ (π.at z X) y)
    (e : y.2 (oracle (.a key.rho)) = some (π.OK (.a key.rho))) : Stores y key := by
  obtain ⟨h1, h2, h3, h4, h5, A, h6, h7⟩ := h
  obtain rfl : π.OK (.a key.rho) = A := Option.some.inj (f.symm.trans h6)
  rw [B'.inner] at h2 h4 h7
  refine ⟨B.clean (mt B'.flagged.2 h1), B.inner ▸ h2, h3, B.inner ▸ h4, ?_, _, e, B.inner ▸ h7⟩
  obtain ⟨v', l', e', -⟩ := B'.shape
  rw [e'] at h5
  obtain ⟨x', born, u', b, e, -, c, A⟩ := B.shape
  obtain ⟨v, l, rfl, -⟩ := b.shape
  have same (a b) : u'.key (.inr (Lines.wide π.l key.run)) a b = X.u.key (.inr key.run) a b := by
    rw [OnHosts.Notes.key, A.record, Pairwise.Notes.key]
  rw [e]
  intro a ha
  refine ⟨(A.record _ _).symm ▸ (h5 a ha).1, fun b hb => ?_⟩
  dsimp only
  rw [same, same]
  exact (h5 a ha).2 b hb

def Asks (t : (whole π.s π.k π.last).σ) (o : (whole π.s π.k π.last).Z) : Prop :=
  ∃ a, ∃ f : (whole π.s π.k π.last).V o → _, raise ((whole π.s π.k π.last).host a t) = .ask o fun v => .ret (f v, t)
theorem asks_of {a o u} {t : π.site.new.σ} {f : π.site.Λ.V o → _} (h : (world π.s π.k π.last).B.free a = true)
    (e : π.site.Λ.host 0 a (t.2.2.2.1.2.lines 0).2 = .ask (.inr o) fun v => .ret (f v, (t.2.2.2.1.2.lines 0).2)) :
    Asks (π := π) (u, t) (.inr (.inl o)) := by
  refine ⟨.act (.ora (.free a)), fun v => some (some (f v)), ?_⟩
  show raise (_ <$> Prog.bind (right (π.site.new.host (.ora (.free a)) t)) _) = _
  rw [Lines.Even.new_asks h e]
  rfl
theorem Three.asks (B : Three π g₀ (π.at z X) y) : (∀ o, Asks y.1 (oracle o)) ∧ ∀ o, Asks y.1 (block o) := by
  obtain ⟨x', born, u', b, e, -⟩ := B.shape
  obtain ⟨v, l, rfl, -⟩ := b.shape
  rw [e]
  refine ⟨fun o => asks_of (a := .move (.base (.inl (.up ⟨.ora o, trivial⟩)))) rfl (host_ora o),
    fun o => asks_of (a := .move (.base (.inr o))) rfl (host_block ?_ o)⟩
  show Clear _ _ _ _ (Function.update (Lines.start π.site.Λ) π.l _ π.l).2
  rw [Function.update_self]
  rfl
theorem asks_all (l : List (whole π.s π.k π.last).Z) (B : Three π g₀ x y) (h : ∀ o ∈ l, Asks y.1 o) : ∃ T,
    Follows y (y.1, T) ∧ Three π g₀ x (y.1, T) ∧ ∀ o ∈ l, T o = some (π.ans o) := by
  obtain ⟨x', t, b₁, b₂, b₃, b₄⟩ := B
  induction l with
  | nil => exact ⟨y.2, .refl, ⟨x', t, b₁, b₂, b₃, b₄⟩, nofun⟩
  | cons o l ih =>
    obtain ⟨T₁, a, ⟨_, _, -, -, -, b⟩, d⟩ := ih fun o ho => h o (List.mem_cons_of_mem _ ho)
    obtain ⟨c, f, e⟩ := h o List.mem_cons_self
    obtain ⟨T₂, m, b', at'⟩ := Walk.asked ans_mem o (fun v => (f v, y.1)) T₁ b
    exact ⟨T₂, a.tail ⟨c, f _, by unfold Moves; rw [e]; exact m⟩, ⟨x', t, b₁, b₂, b₃, b'⟩,
      fun u hu => (List.mem_cons.1 hu).elim (· ▸ at') fun hu => (Late.Wit.Carry.fixed_of_lazy _ _ _ m).1 u _ (d u hu)⟩
theorem took_asks {t : Moulin.Engine.Task (E G)} {σ} (hb : π.b₀.1 = 0) (src : ∀ v : Carry.Ledger (E G), g₀ <+: v.gates →
      v.source ∅ (fun no => (recOf no).run) t = some (.string σ 0))
    (h : ∀ j ∈ t.old ∪ t.new, ∃ i : ℕ, ∃ a ∈ X.w.runs[i]?, a.party = j ∧ a.dg.1 = t ∧ a.dg.2 ≠ []) (B : Three π g₀ (π.at z X) y) :
    ∃ T, Follows y (y.1, T) ∧ Three π g₀ (π.at z X) (y.1, T) ∧ Took (y.1, T) t σ := by
  obtain ⟨T, q, B', at'⟩ := asks_all [block none, block (some σ)] B (by simpa using ⟨B.asks.2 _, B.asks.2 _⟩)
  refine ⟨_, q, B', π.b₀, π.b₀, at' _ (by simp), at' _ (by simp), fun j hj => ?_⟩
  obtain ⟨x', born, u', b, -, e, -⟩ := B.shape
  obtain ⟨v, l, rfl, S, g⟩ := b.shape
  obtain ⟨i, a, ha, e1, e2, e3⟩ := h j (mem_sdiff.1 hj).1
  obtain ⟨x, hx, -, hr⟩ := (S.runs _ a ha).ring (.inr (.inr e3))
  rw [e2, src v g] at hx
  cases hx
  have keys := (Link.Wit.pair π.link π.last π.OK π.b₀ hb).keys
  refine ⟨i, 0, ⟨Carry.run a, by dsimp only; rw [e]; exact Carry.get_world.trans (congrArg _ ha), e1, congrArg (·.at 0) e2⟩, ?_⟩
  rw [keys]
  dsimp only [ledger]
  rw [e]
  exact hr

theorem opens {w v b w₀ v₀} {r : Committee} (hd : π.d = .of π.k.K w v) (hr : π.dr = .of π.k.K w₀ v₀) (pass : Wit.Passes π.k π.d.pk b r)
    (hk : π.keys = r.keys) (hρ : π.ρ = π.k.number (π.k.index b) (r.shape π.d.pk)) :
    ∃ y, Opens π.d b π.ρ y ∧ Three π [] (π.at (zero 0) (empty _)) y := by
  let t : π.site.new.σ := (π.d, .init, π.d.pk, (π.d.pk, ⟨[], Lines.start _⟩), .empty)
  have first : Walk π.site.high (π.site.new.first ()) (((π.d.pk, ()), π.d.pk), t) :=
    (hd ▸ (Walk.unif (w, v)).map _ : Walk _ (OnHosts.hosts π.k.K) π.d).bind (.ret _)
  have take : (OneWorld.taking (β := α) π.k (world π.s π.k π.last)).host (.take b) (π.d.pk, []) = (fun _ => (some π.ρ, π.taken)) <$>
      call (Sum.inl (Up.seat (Wit.hosts π.d.pk π.ρ π.keys))) := by
    rw [Plan.taken, hk, hρ]
    simp only [OneWorld.taking, pass.1, Option.filter, pass.2.1, decide_true, if_true]
    rfl
  obtain ⟨T₀, m₀, q₀⟩ := (walk_up (π := π) (p := (whole π.s π.k π.last).first ()) (a := (_, (π.d.pk, []), t))
    ((Wit.Gate.walk_right first).bind (.ret _))).tabled ans_mem (fun _ => none) nofun
  let u : OnHosts.Notes π.k.N (T G) := { OnHosts.Notes.init with host := Wit.hosts π.d.pk π.ρ π.keys }
  let t' : π.site.new.σ := (π.d, u, π.d.pk, (π.d.pk, ⟨[], Lines.start _⟩), ⟨[], [], false, Wit.hosts π.d.pk π.ρ π.keys⟩)
  obtain ⟨T₁, m₁, q₁⟩ := (walk_up (π := π) (under_call.1 (Wit.Gate.comp_walk (L := OneWorld.taking (β := α) π.k (world π.s π.k π.last))
    (Γ := OneWorld.linked π.k (world π.s π.k π.last)) (O₀ := fun _ => ()) (O := π.site.high) (r := ()) (s' := t) (s'' := t') take (.ret _)))).tabled
    ans_mem T₀ q₀
  let z' : CheckKeys.Post G := ([], (zero (G := G) 0).2)
  refine ⟨((π.taken, t'), T₁), ⟨_, (_, T₀), m₀, rfl, m₁⟩, (π.dr, .init, (), (.empty, Carry.lay _ .empty ⟨[], [], [], []⟩ z'), ⟨[], [], false⟩),
    t', ⟨_, rfl, rfl, _, _, _, _, z', rfl, rfl, ⟨rfl, ⟨rfl, rfl, nofun⟩, fun _ _ h => (by simp [empty] at h), le_rfl,
      fun _ h => (by cases h), .nil⟩, List.nil_prefix⟩, ⟨[], u, rfl, rfl, ?_, rfl, fun _ _ => rfl, fun _ _ => .inl ⟨rfl, rfl⟩,
      fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => by simp [u, OnHosts.Notes.init, Pairwise.Notes.init]⟩, rfl, q₁⟩
  exact congrArg (fun l => (π.d, u, π.d.pk, (π.d.pk, Lines.Stay.All.mk [] l), _)) (Function.update_eq_self _ _).symm
end MoulinUnaided.Whole.Lines.Wit.Play
