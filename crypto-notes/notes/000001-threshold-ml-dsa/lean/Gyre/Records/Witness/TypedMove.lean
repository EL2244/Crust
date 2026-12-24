import Gyre.Records.Witness.TypedKey
import Gyre.Records.Witness.Move
/-! # An honest run moves a key to another record -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Members View Event Plan Suite Ext)
open Gyre.Reshare (Committee program slice gift)
open Gyre.Reshare.Witness (honest mem_honest)
open Gyre.Keyed (Key Digest)
open Gyre.Records.Witness (gifted renewed renewed_spec)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π} {b : Book p.N π}
  {s : State p π} {c : Cfg w Γ H E} {o : Option Digest} {k : Held p π} {K : Vec 5 Fq[X]} {R : Record p π}

/-- The task that moves the sharing `k` to the record `R`, and the sharing that a newcomer then holds. -/
def Scene.reshare (w : Scene p π) (k : Held p π) (R : Record p π) : Duty p π :=
  let d := w.hash (.key k.rho k.t)
  ⟨.reshare k.name 0, w.hash (.task (.reshare k.name 0) k.committee (some d) (some (w.record R))), k.record, k.purpose, k.committee, R,
    (k.rho, k.t, d), k.root, k.fit⟩
def Scene.moved (w : Scene p π) (k : Held p π) (R : Record p π) (sid V : Digest) : Held p π :=
  ⟨k.party, w.hash (.name sid V (w.hash (.key k.rho k.t))), k.rho, k.t, R, w.purpose R, w.record R, k.root, k.fit ∧ R.com.Fit⟩
theorem Holds.enlists (h : Holds c o k K) (new : Listed w c.s.seeds c.b (some k.purpose) R) (h₁ : R.origin = k.name) (h₂ : R.parent = k.committee)
    {i} (hi : i ∈ honest k.record.com) {a} (ha : (w.z.kem a).1 = k.record.keys i) : Enlists w c.s.seeds c.s.disk c.b (w.reshare k R) K i a := by
  obtain ⟨hm, hc⟩ := mem_honest.1 hi
  have e : Typed.find (c.s.disk.map (·.1)) i k.name = some { k with party := i } := by
    rw [Typed.find, List.find?_map]; exact congrArg (Option.map Prod.fst) (h.stored hi)
  refine ⟨?_, congrArg (fun x => (Option.map Prod.snd x).getD 0) (h.stored hi), new.seated⟩
  show Gives w c.b (enlist w.enc _ _ i (.reshare k.name 0) R (w.links R)) _
  unfold enlist
  refine (gives_named R).bind (new.checks.bind ?_)
  rw [if_pos ⟨h₁, ⟨_, e, h₂⟩, trivial⟩]
  refine Gives.bind (a := some (w.reshare k R)) (by beta_reduce; rw [e]; exact (gives_hash _).bind ((gives_hash _).bind (Gives.pure rfl))) (Gives.pure ?_)
  simp only [Option.bind_some, Scene.reshare, if_pos (And.intro h.listed.ok hm), h.purpose, h.seeded.slot_eq (h.listed.drawn i hm hc) ha,
    Option.map_some]
/-- The parcel of giver `i` for newcomer `j`: the share under the stream of their link. -/
def Scene.gift (w : Scene p π) (σ : Drawn p π) (d : Duty p π) (sid V : Digest) (i : Party p) (share : Party p → Vec 5 Fq) (j : Party p) : Gift π :=
  let e := w.toward σ i d.purpose d.who.com (d.next.keys j)
  (e.1, fun k => share j k + nth (w.g (.give e.2 e.1 sid V (num d.who.com i) (num d.next.com j))) k)
/-- The parcels for the members of a committee, and their digests. -/
def among (c : Committee p) (a : Party p → Gift π) (j : Party p) : Option (Gift π) := if j ∈ c.members then some (a j) else none
def Scene.tally (w : Scene p π) (c : Committee p) (a : Party p → Gift π) : List Digest :=
  (everyone c).map fun j => (among c a j).elim 0 fun x => w.hash (.gift x)
theorem step_gift (G : Γ.Good) {n U sd j} (h : s.procs[n]? = some (B.proc w U sd j)) (hj : j ∉ p.C) (ok : B.com.Ok)
    (mem : j ∈ B.com.members) (hσ : s.seeds = B.σ) {name}
    (hk : B.duty.job = .reshare name 0) (shown : ∀ l ∈ B.duty.next.com.members, ∀ a, (w.z.kem a).1 = B.duty.next.keys l → a ∈ b.shown) {v k}
    (hp : place Γ H E (B.proc w U sd j) = (.tell v k, (B.plan w Γ H E U).2)) :
    let a := w.gift B.σ B.duty (B.sid w) (B.view w U) j fun l k => (slice v l).getD k 0
    Ends w b (fun y b' => Moved (B.marks w) s n (B.proc w (U ++ [.told]) (fun i => B.shares w Γ H E U [] :: sd i) j) [] y.2 ∧
      (y.1.parcels = among B.duty.next.com a ∧ y.1.digests = w.tally B.duty.next.com a ∧
        y.1.sigs j = some (w.on j .given (.given B.duty.task (B.sid w) (B.view w U) (w.tally B.duty.next.com a)))) ∧
      Signed w b' j .given (.given B.duty.task (B.sid w) (B.view w U) (w.tally B.duty.next.com a)) ∧
      ((B.plan w Γ H E U).2 → ∃ x ∈ y.2.first, x.job = B.duty.job ∧ x.sid = B.sid w ∧ x.V = B.view w U))
      (drive w.enc w.mat Γ H E w.z.public (.release n) s) := by
  intro a
  rw [drive_at h rfl rfl trivial, proc_snoc]; unfold step
  have hk' : (B.proc w U sd j).duty.job = .reshare name 0 := hk
  simp only [hp, hk']
  refine (gives_sharing G _).bind ?_
  let links (l : Party p) := if l ∈ B.duty.next.com.members then some (w.toward B.σ j B.duty.purpose B.duty.who.com (B.duty.next.keys l)) else none
  refine Gives.bind (a := some links) ((Gives.each (v := links) fun l => ?_).map (if_neg fun ⟨l, hl, e⟩ => by
    simp [links, show l ∈ B.duty.next.com.members from hl] at e)) ?_
  · simp only [links, hσ]
    show Gives w b (if l ∈ B.duty.next.com.members then _ else _) _
    split
    · exact gives_linkTo ok mem _ _ (shown l ‹_›)
    · exact Gives.pure rfl
  refine (Gives.each (v := among B.duty.next.com a) fun l => ?_).bind (((gives_hash _).map rfl).bind ?_)
  · simp only [links, among]; split
    · exact (gives_ask (.give ..)).map rfl
    · exact Gives.pure rfl
  refine Ends.bind (Q := fun y b' => (y.parcels = among B.duty.next.com a ∧ y.digests = w.tally B.duty.next.com a ∧
      y.sigs j = some (w.on j .given (.given B.duty.task (B.sid w) (B.view w U) (w.tally B.duty.next.com a)))) ∧
    Signed w b' j .given (.given B.duty.task (B.sid w) (B.view w U) (w.tally B.duty.next.com a))) ((Gives.mapM (fun l => ?_) _).bind
    ((ends_sign hj _ _).bind fun _ _ _ x => Ends.pure fun _ l => ⟨⟨rfl, rfl, x.1⟩, x.2.mono l⟩)) fun y _ _ x => Ends.pure fun _ l =>
      ⟨?_, x.1, x.2.mono l, fun lk => ?_⟩
  · cases among B.duty.next.com a l
    exacts [Gives.pure rfl, gives_hash _]
  · dsimp only; split
    exacts [moved_mark _ _ _ ⟨B.view w U, 0, .inl rfl, by simp only [hk]; rfl⟩, moved_set ..]
  · dsimp only; split
    · exact ⟨_, List.mem_cons_self, hk.symm, rfl, rfl⟩
    · rename_i x; rw [hk]; exact not_not.1 fun y => x ⟨lk, y⟩
/-- A newcomer stores the value at 0 of the polynomials on which the shares of the givers `D` lie, and signs its receipt. -/
theorem step_receive {σ sid V j i₀ v₀} (hs : Seeded w s.seeds b) (hσ : Seeded w σ b) (new : Listed w σ b (some k.purpose) R) (pre : σ <+: s.seeds)
    (hk : k.committee = w.record k.record) (h₁ : R.origin = k.name) (h₂ : R.parent = k.committee)
    (old : s.disk.find? (fun x => x.1.name = k.name ∧ (x.1.rho, x.1.t) = (k.rho, k.t)) = some ({ k with party := i₀ }, v₀)) (hj : j ∈ honest R.com)
    (own : Listed w σ b o k.record)
    (fit : k.record.com.Fit) {D : Finset (Party p)} (hD : D ⊆ k.record.com.members) (many : 2 * k.record.com.f + 1 ≤ #D)
    {Q : Party p → Fin (5 * 256) → Fq[X]} (deg : ∀ x, (Q j x).natDegree ≤ k.record.com.f) :
    let d := w.reshare k R
    let a (i : Party p) := w.gift σ d sid V i fun l x => (Q l x).eval (k.record.com.point i)
    (∀ i ∈ D, Signed w b i .given (.given d.task sid V (w.tally R.com (a i)))) →
    Ends w b (fun y _ => y.1.stored ∧ y.2 = { s with disk := s.disk ++ [({ w.moved k R sid V with party := j }, fun x => (Q j x).eval 0)] })
      (drive w.enc w.mat Γ H E w.z.public (.receive j k.record.toSheet (k.rho, k.t) R.toSheet (w.links R) sid V (fun i => if i ∈ D then
        some (w.tally R.com (a i), w.on i .given (.given d.task sid V (w.tally R.com (a i))), a i j) else none) 0) s) := by
  intro d a signed
  have ok := own.ok
  obtain ⟨hm, hc⟩ := mem_honest.1 hj
  have mem := new.drawn j hm hc
  obtain ⟨n, hn⟩ := List.getElem?_of_mem mem
  obtain ⟨lt, key, -⟩ := hσ n _ hn
  let good (i : Party p) := if i ∈ D then some (w.tally R.com (a i), a i j) else none
  let got (i : Party p) := if i ∈ D then some (List.ofFn fun x => (Q j x).eval (k.record.com.point i)) else none
  unfold drive
  dsimp only
  rw [own.seated, new.seated]
  refine Gives.bind (a := some ⟨⟨n, lt⟩, d.task, { w.moved k R sid V with party := j }, good⟩) ?_ ?_
  · unfold welcome
    refine (gives_named _).bind ((gives_named _).bind ?_)
    simp only [hs.slot_eq (pre.subset mem) key.symm]
    refine new.checks.bind ?_
    rw [if_neg (not_not.2 ⟨h₂.trans hk, hm, ok, fit, trivial⟩), h₁, ← hk]
    refine (gives_hash _).bind ((gives_hash _).bind ((Gives.each (v := good) fun i => ?_).bind ((gives_hash _).bind (Gives.pure ?_))))
    · simp only [good]; split; swap; · exact Gives.pure rfl
      rename_i x
      refine (gives_hash _).bind ((gives_signed (own.vk i (hD x)) (signed i x)).bind (Gives.pure (if_pos ⟨hD x, trivial, ?_⟩)))
      have : j ∈ everyone R.com := roll_mem.2 (by simp [hm])
      simp only [Scene.tally, List.getElem?_map, List.getElem?_idxOf this, Option.map_some, among, if_pos hm, Option.elim_some]
    · rw [show (s.disk.map (·.1)).find? (fun h => h.name = k.name ∧ (h.rho, h.t) = (k.rho, k.t)) = some { k with party := i₀ } from
        List.find?_map.trans (congrArg (Option.map Prod.fst) old)]
      rfl
  refine (Gives.each (v := got) fun i => ?_).bind ?_
  · simp only [good, got]; split; swap; · exact Gives.pure rfl
    exact (hσ.opens i mem (.inr rfl) key.symm).bind ((gives_ask (.give ..)).bind
      (Gives.pure (congrArg some (congrArg List.ofFn (funext fun k => add_sub_cancel_right ..)))))
  have e : ({i | (got i).isSome} : Finset (Party p)) = D := by
    ext i; by_cases c : i ∈ D <;> simp [got, c, -List.ofFn_succ]
  rw [e, Reshare.pick_true ok hD Subset.rfl many (by simp) deg fun i hi x => by
    simp only [got, if_pos hi, Option.getD_some]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact x.2), List.getElem_ofFn]]
  exact Ends.map (Ends.map ((ends_sign hc _ _).imp fun _ _ _ _ => ⟨rfl, rfl⟩))

variable (G : Γ.Good) (h : Holds c o k K) {r : ℕ} {X : Finset (Party p)} (q : Quorum k.record.com X)
  (new : Listed w c.s.seeds c.b (some k.purpose) R) (h₁ : R.origin = k.name) (h₂ : R.parent = k.committee)
  (room : Room (.reshare k.name 0) k.record.com R.com r (1280 * R.com.f)) (hl : c.s.procs.length + #(honest k.record.com) ≤ p.procs)
/-- The move `receive` of party `j` carried digests, signatures and parcels that holders had released, and got the reply that a share is stored. -/
def Received (log : List (Move p π × Sent p π)) (j : Party p) : Prop :=
  ∃ who key c links sid V a y, (.receive j who key c links sid V a 0, y) ∈ log ∧ y.stored ∧ ∀ i, ∀ g ∈ a i,
    ∃ n x, (.release n, x) ∈ log ∧ x.digests = g.1 ∧ x.sigs i = some g.2.1 ∧ x.parcels j = some g.2.2
theorem Received.mono {c' : Cfg w Γ H E} {n T j} (h : Received c.log j) (a : After n T c c') : Received c'.log j :=
  let ⟨_, _, _, _, _, _, _, _, x, y, z⟩ := h
  ⟨_, _, _, _, _, _, _, _, a.logged x, y, fun i g hg => let ⟨_, _, u, v⟩ := z i g hg; ⟨_, _, a.logged u, v⟩⟩
/-- The marks of a resharing. -/
def moving (k : Held p π) (R : Record p π) : Set Mark := {x | x.job = .reshare k.name 0 ∧ x.root = k.root ∧ x.count = 0 ∧ (x.breaks ↔ k.fit ∧ ¬ R.com.Fit)}
include G h q new h₁ h₂ room hl
/-- The honest holders run a resharing and send their parcels. -/
theorem Holds.gives : ∃ c' M O V τ, let d := w.reshare k R; let sid := w.hash (.list d.task M O)
      let a (i : Party p) := w.gift c.s.seeds d sid V i fun l x => (gifted K τ R.com l x).eval (k.record.com.point i)
      After (8 * #(honest k.record.com)) (moving k R) c c' ∧ c'.s.seeds = c.s.seeds ∧ c'.s.disk = c.s.disk ∧
      c'.s.procs.length = c.s.procs.length + #(honest k.record.com) ∧ (∀ l x, (gifted K τ R.com l x).natDegree ≤ k.record.com.f) ∧
      ∀ i ∈ honest k.record.com, Signed w c'.b i .given (.given d.task sid V (w.tally R.com (a i))) ∧
        (∃ x ∈ c'.s.first, x.job = d.job ∧ x.sid = sid ∧ x.V = V) ∧
        ∃ n y, (.release n, y) ∈ c'.log ∧ y.parcels = among R.com (a i) ∧ y.digests = w.tally R.com (a i) ∧
          y.sigs i = some (w.on i .given (.given d.task sid V (w.tally R.com (a i)))) := by
  obtain ⟨slot, c₀, a₀, ok, s₀, d₀, n₀, at₀⟩ := begin c (w.reshare k R) q K h.seeded h.listed h.purpose h.low hl
    fun i hi a ha => h.enlists new h₁ h₂ hi ha
  set B := w.whole (w.reshare k R) c.s X o slot K
  have hn : 1280 * R.com.f ≤ B.size := room.2.trans_eq (congrArg (· * _) (room.1 _).symm)
  have e₀ : (B.plan w Γ H E []).1 = Reshare.moveRest (Reshare.gifts R.com K (B.tape w)) := if_pos hn
  obtain ⟨c₁, sd₁, y₁, d₁⟩ := all_echo G ok at₀ e₀
  obtain ⟨c₂, sd₂, y₂, d₂⟩ := all_echo G (ok.mono y₁.after.book) y₁.here (by rw [plan_snoc, e₀]; rfl)
  have y := y₁.trans y₂
  have e₂ : B.plan w Γ H E ([] ++ [.echoed] ++ [.echoed]) = _ := Reshare.tell_run K (B.tape w) _ hn
  let V := B.view w ([] ++ [.echoed] ++ [.echoed])
  let a (i : Party p) := w.gift c.s.seeds B.duty (B.sid w) V i fun l x => (gifted K (B.tape w) R.com l x).eval (k.record.com.point i)
  obtain ⟨c₃, y₃, d₃, q₃⟩ := group (fun _ => rfl) (fun j => .release (B.num j)) (fun _ => [])
    (fun j y s b => (y.parcels = among R.com (a j) ∧ y.digests = w.tally R.com (a j) ∧
        y.sigs j = some (w.on j .given (.given B.duty.task (B.sid w) V (w.tally R.com (a j))))) ∧
      Signed w b j .given (.given B.duty.task (B.sid w) V (w.tally R.com (a j))) ∧ ∃ x ∈ s.first, x.job = B.duty.job ∧ x.sid = B.sid w ∧ x.V = V)
    (fun _ _ _ _ _ x z => ⟨z.1, z.2.1.mono x.book, z.2.2.imp fun _ u => ⟨x.old u.1, u.2⟩⟩) y₂.here fun j hj _ c' x sd e => by
      have := step_gift G e (ok.honest j hj) ok.listed.ok (ok.members j (by simp [ok.dealers j hj])) (sd.trans (y.seeds.trans s₀)) rfl
        (new.mono (List.prefix_refl _) ((a₀.trans y.after).trans x).book).shown (place_is G j (congrArg Prod.fst e₂) _)
      simp only [Reshare.slice_gift] at this
      exact this.imp fun _ _ _ z => ⟨z.1, z.2.1, z.2.2.1, z.2.2.2 (congrArg Prod.snd e₂)⟩
  have all := a₀.trans (y.trans y₃).after
  refine ⟨c₃, hellos B.com B.M, pairs B.com ∅, V, B.tape w, all.mono (by change 3 * #B.D + (2 * #B.D + 2 * #B.D + #B.D) ≤ 8 * #B.D; omega) ?_, (y.trans y₃).seeds.trans s₀,
    by rw [d₃, d₂, d₁, d₀, Keyed.Witness.flat_nil, List.append_nil], (y.trans y₃).count.trans n₀, fun l x => ?_, fun i hi => ?_⟩
  · rintro _ ⟨_, _, rfl | ⟨_, _, _, ⟨⟩⟩, rfl⟩; exact ⟨rfl, rfl, rfl, fun x => x.2, fun x => ⟨rfl, x⟩⟩
  · exact (natDegree_add_le _ _).trans (max_le (h.low x) (natDegree_sum_le_of_forall_le _ _ fun e _ =>
      (natDegree_smul_le _ _).trans (tape_low (B := B) _)))
  · obtain ⟨y, lg, z⟩ := q₃ i hi
    exact ⟨z.2.1, z.2.2, _, y, lg, z.1⟩
/-- They move the key to the new record. If the new name differs from those on the disk, the honest newcomers then hold the key under it. -/
theorem Holds.moves (fit : k.record.com.Fit)
    (fresh : ∀ M O V, ∀ x ∈ c.s.disk, x.1.name ≠ (w.moved k R (w.hash (.list (w.reshare k R).task M O)) V).name) :
    ∃ c' sid V K', let k' := w.moved k R sid V
      After (8 * #(honest k.record.com) + #(honest R.com)) (moving k R) c c' ∧ Holds c' (some k.purpose) k' K' ∧ c'.s.seeds = c.s.seeds ∧
      c'.s.procs.length = c.s.procs.length + #(honest k.record.com) ∧ c'.s.disk = c.s.disk ++ entries k' K' ∧
      (∀ x ∈ c.s.disk, x.1.name ≠ k'.name) ∧ (∀ x, (K' x).eval 0 = (K x).eval 0) ∧ (∃ x ∈ c'.s.first, x.job = .reshare k.name 0) ∧
      ∀ j ∈ honest R.com, Received c'.log j := by
  obtain ⟨c₁, M, O, V, τ, a₁, s₁, d₁, n₁, deg, sent⟩ := h.gives G q new h₁ h₂ room hl
  set sid := w.hash (.list (w.reshare k R).task M O)
  set k' := w.moved k R sid V
  have val (j) : entry k' (renewed K τ R.com.f) j = ({ k' with party := j }, fun x => (gifted K τ R.com j x).eval 0) :=
    congrArg _ (funext fun x => (renewed_spec K τ R.com x).2.2 j)
  obtain ⟨j₀, hj₀⟩ : (honest k.record.com).Nonempty := card_pos.1 (by have := q.quorum; have := h.listed.ok.2.1; omega)
  have all : ∀ L : List (Party p), (∀ j ∈ L, j ∈ honest R.com) → ∃ c', After L.length (moving k R) c₁ c' ∧ c'.s.seeds = c₁.s.seeds ∧
      c'.s.procs = c₁.s.procs ∧ c'.s.disk = c₁.s.disk ++ L.map (entry k' (renewed K τ R.com.f)) ∧
      ∀ j ∈ L, Received c'.log j := by
    intro L
    induction L using List.reverseRecOn with
    | nil => exact fun _ => ⟨c₁, .refl _, rfl, rfl, by simp, nofun⟩
    | append_singleton L j ih =>
      intro hL
      obtain ⟨c₂, a₂, s₂, p₂, d₂, r₂⟩ := ih fun i hi => hL i (by simp [hi])
      have l := a₁.trans a₂
      have hs := (s₂.trans s₁).symm ▸ h.seeded.mono l.book
      obtain ⟨i₀, -, old⟩ := (h.mono l hs).find (P := fun x => x.1.name = k.name ∧ (x.1.rho, x.1.t) = (k.rho, k.t))
        (fun _ x => (of_decide_eq_true x).1) hj₀ (by simp [entry])
      obtain ⟨c₃, y, a₃, lg, st, e⟩ := c₂.move (T := moving k R) (.receive ..) (P := fun y s _ => y.stored ∧ s = { c₂.s with
          disk := c₂.s.disk ++ [({ k' with party := j }, fun x => (gifted K τ R.com j x).eval 0)] })
        ((step_receive hs (h.seeded.mono l.book) (new.mono (List.prefix_refl _) l.book) l.seeds h.committee h₁ h₂ old
          (hL j (by simp)) (h.listed.mono (List.prefix_refl _) l.book) fit sdiff_subset (h.listed.ok.2.1.trans q.quorum) (deg j) fun i hi => (sent i hi).1.mono a₂.book).imp
          fun y _ _ x => ⟨by rw [x.2]; exact .same (List.prefix_append ..) (List.prefix_refl _), x⟩)
      refine ⟨c₃, by simpa using a₂.trans a₃, by rw [e, s₂], by rw [e, p₂], by simp [e, d₂, val], fun i hi => ?_⟩
      rcases List.mem_append.1 hi with hi | hi
      · exact (r₂ i hi).mono a₃
      · obtain rfl := List.mem_singleton.1 hi
        refine ⟨_, _, _, _, _, _, _, y, lg, st, fun u g hg => ?_⟩
        dsimp only at hg
        split at hg <;> cases hg
        obtain ⟨n, x, h1, h2, h3, h4⟩ := (sent u ‹_›).2.2
        exact ⟨n, x, (a₂.trans a₃).logged h1, h3, h4, by rw [h2]; exact if_pos (mem_honest.1 (hL i (by simp))).1⟩
  obtain ⟨c₂, a₂, s₂, p₂, d₂, r₂⟩ := all (honest R.com).toList fun j hj => mem_toList.1 hj
  have a := a₁.trans a₂
  rw [d₁] at d₂
  obtain ⟨x, hx, e, -⟩ := (sent j₀ hj₀).2.1
  exact ⟨c₂, sid, V, renewed K τ R.com.f, by simpa using a, ⟨(s₂.trans s₁).symm ▸ h.seeded.mono a.book, new.mono a.seeds a.book, rfl, rfl,
    fun x => (renewed_spec K τ R.com x).1, _, d₂ ▸ List.prefix_refl _, fresh M O V⟩, s₂.trans s₁, by rw [p₂, n₁], d₂, fresh M O V,
    fun x => (renewed_spec K τ R.com x).2.1, ⟨x, a₂.old hx, e⟩, fun j hj => r₂ j (mem_toList.2 hj)⟩
end Gyre.Records.Typed.Witness
