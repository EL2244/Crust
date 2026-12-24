import Gyre.Records.Witness.TypedWins
import Gyre.Band.Engine.Witness.Armed
/-! # Witness: a key that has moved to another record signs there, with short masks and with wide masks -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party View Event Plan Suite gyre gyreGood Valid muOf prepareAll readyIn spend)
open Gyre.Engine.Witness (Path together_one set_path)
open Gyre.Reshare (Committee)
open Gyre.Reshare.Witness (honest mem_honest)
open Gyre.Keyed (Digest)
open Gyre.Band.Engine (band atLeast atLeast_run)
open Gyre.Records.Witness (Fine)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-! ## Accepted attempts -/
variable (p Γ H E) in
/-- The tape `τ` prepares the attempt `r`, and the message `m` makes it an accepted one, with the joint openings `os`, the last vector `last` and
the signature `σ`. -/
structure Attempt (key : Rho × Vec 6 Fq) (s1 : Vec 5 Fq) (m : Bytes) (τ : Fin Γ.len → Fq) (r : Γ.Ready Fq) (os : List (List Fq)) (last : List Fq)
    (σ : Sig) : Prop where
  prepared : ∃ o, (Γ.prepare (E key.1) τ).run = (o, some r) ∧ (o.map List.length).sum ≤ 16 ^ 6 ∧ o.length = 10 ∧ 10 ≤ Γ.rounds
  opens : (Γ.finish H (E key.1) key.2 s1 r (muOf H (.of (key.1, E key.1) key.2) m)).run = (os ++ [last], some σ)
  valid : Valid H (key.1, E key.1) key.2 m σ
  few : os.length ≤ 3
  path : ∀ l, let c := spend Γ H (.of (key.1, E key.1) key.2) key.2 s1 0 2 none [r]; let V : View p := .message m :: .echoed :: os.map .shown
    Path False c l V ∧ ∃ y, (c.run V).1 = .tell last y
attribute [local irreducible] prepare keyPrepare keyFinish finish outcome in
theorem attempt_short (H E) (κ : KeyDraw) (m : Bytes) :
    ∃ τ r os last σ, Attempt p gyre H E (κ.2.2, image (E κ.2.2) κ.key) (modq κ.key.1) m τ r os last σ := by
  obtain ⟨τ, o, hκ, -⟩ := key_tape κ
  obtain ⟨Φ, hΦ⟩ := Main.prepares (E κ.2.2)
  obtain ⟨o', r₀, hr₀, h10, ho'⟩ := Engine.Witness.tape_fits (E κ.2.2)
  let mu := muOf H (.of (κ.2.2, E κ.2.2) (image (E κ.2.2) κ.key)) m
  obtain ⟨x, σ, hx⟩ := Online.accepted H (E κ.2.2) κ.key r₀.d mu (size_key κ).1 (size_key κ).2
  rw [attempt_law, PMF.mem_support_map_iff] at hx
  obtain ⟨δ, -, hδ⟩ := hx
  have hτ := hΦ (fun _ => Engine.Witness.low) δ
  rw [hr₀] at hτ
  have hf := finish_run H (E κ.2.2) κ.key r₀.d mu δ
  rw [hδ] at hf
  obtain ⟨o₁, o₂, last, hos⟩ := List.length_eq_three.1 (show (openings r₀.d x).length = 3 by
    unfold outcome at hδ
    dsimp only at hδ
    split at hδ
    · rw [← (Prod.mk.inj hδ).1]; rfl
    · cases (Prod.mk.inj hδ).2)
  have valid := Main.signs H E _ (Φ (fun _ => Engine.Witness.low, δ)).1 _ (δ.ready (E κ.2.2) r₀.d) m σ (congrArg Prod.snd hκ)
  rw [Main.generates.2] at valid
  replace valid := valid (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
  rw [hos] at hf
  exact ⟨_, δ.ready (E κ.2.2) r₀.d, [o₁, o₂], last, σ, ⟨o', hτ, ho', h10, le_rfl⟩, hf, valid, by simp,
    fun l => set_path H gyreGood rfl _ _ _ m _ False l (congrArg Prod.fst hf)⟩
attribute [local irreducible] Band.Circuit.prepare keyPrepare keyFinish Band.Circuit.finish Band.Circuit.outcome in
theorem attempt_wide (H E) (κ : KeyDraw) (m : Bytes) :
    ∃ τ r os last σ, Attempt p band H E (κ.2.2, image (E κ.2.2) κ.key) (modq κ.key.1) m τ r os last σ := by
  obtain ⟨τ, o, hκ, -⟩ := key_tape κ
  obtain ⟨Φ, hΦ⟩ := Band.Circuit.Main.prepares (E κ.2.2)
  obtain ⟨o', r₀, hr₀, h10, ho'⟩ := Band.Engine.Witness.tape_fits (E κ.2.2)
  let mu := muOf H (.of (κ.2.2, E κ.2.2) (image (E κ.2.2) κ.key)) m
  obtain ⟨x, σ, hx⟩ := Band.accepted H (E κ.2.2) κ.key r₀.d mu (size_key κ).1 (size_key κ).2
  rw [Band.Circuit.attempt_law, PMF.mem_support_map_iff] at hx
  obtain ⟨δ, -, hδ⟩ := hx
  have hτ := hΦ (fun _ => Circuit.Witness.low) δ
  rw [hr₀] at hτ
  have hf := Band.Circuit.finish_run H (E κ.2.2) κ.key r₀.d mu δ
  rw [hδ] at hf
  have hxy := hδ
  unfold Band.Circuit.outcome at hxy
  dsimp only at hxy
  obtain ⟨hy1, hy2⟩ := Prod.mk.inj hxy
  have hacc : x.2.2 ≠ none := fun hn => by
    rw [hy1, Band.signature, hn] at hy2
    exact absurd hy2 (by simp)
  have h4 : (Band.Circuit.openings r₀.d x).length = 4 := Band.Engine.Witness.openings_four hacc (by
    rw [← hy1] at hacc ⊢
    exact Band.Engine.Witness.opened_of hacc)
  obtain ⟨o₁, o₂, o₃, last, hos⟩ : ∃ a b c d, Band.Circuit.openings r₀.d x = [a, b, c, d] := by
    match Band.Circuit.openings r₀.d x, h4 with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have opens : (band.finish H (E κ.2.2) (image (E κ.2.2) κ.key) (modq κ.key.1) (δ.ready (E κ.2.2) r₀.d) mu).run = ([o₁, o₂, o₃, last], some σ) := by
    rw [← hos]; show (atLeast 3 _).run = _
    rw [atLeast_run, hf, h4]; simp
  have valid := Band.Circuit.Main.signs H E _ (Φ (fun _ => Circuit.Witness.low, δ)).1 _ (δ.ready (E κ.2.2) r₀.d) m σ (congrArg Prod.snd hκ)
  rw [Main.generates.2] at valid
  exact ⟨_, δ.ready (E κ.2.2) r₀.d, [o₁, o₂, o₃], last, σ, ⟨o', hτ, ho', h10, le_rfl⟩, opens, valid (congrArg Prod.snd hτ) (congrArg Prod.snd hf),
    le_rfl, fun l => Band.Engine.Witness.set_path3 H Band.Engine.good rfl _ _ _ m _ False l (congrArg Prod.fst opens)⟩

/-! ## The holders sign -/
/-- The task of signing under the sharing `k`, with one attempt. -/
def Scene.signing (w : Scene p π) (k : Held p π) : Duty p π :=
  let d := w.hash (.key k.rho k.t)
  ⟨.sign k.name 0 1, w.hash (.task (.sign k.name 0 1) k.committee (some d) none), k.record, k.purpose, k.committee, k.record, (k.rho, k.t, d), k.root, k.fit⟩
variable {c : Cfg w Γ H E} {o : Option Digest} {k : Held p π} {K : Vec 5 Fq[X]}
theorem Holds.enlists_sign (h : Holds c o k K) {i} (hi : i ∈ honest k.record.com) {a} (ha : (w.z.kem a).1 = k.record.keys i) :
    Enlists w c.s.seeds c.s.disk c.b (w.signing k) K i a := by
  obtain ⟨hm, hc⟩ := mem_honest.1 hi
  have e : Typed.find (c.s.disk.map (·.1)) i k.name = some { k with party := i } := by
    rw [Typed.find, List.find?_map]; exact congrArg (Option.map Prod.fst) (h.stored hi)
  refine ⟨?_, congrArg (fun x => (Option.map Prod.snd x).getD 0) (h.stored hi), h.listed.seated⟩
  show Gives w c.b (enlist w.enc _ _ i (.sign k.name 0 1) k.record (w.links k.record)) _
  unfold enlist
  refine Gives.bind (a := some (w.signing k)) (by beta_reduce; rw [e]; exact (gives_hash _).bind ((gives_hash _).bind (Gives.pure rfl))) (Gives.pure ?_)
  simp only [Option.bind_some, Scene.signing, if_pos (And.intro h.listed.ok hm), h.purpose, h.seeded.slot_eq (h.listed.drawn i hm hc) ha,
    Option.map_some]
variable (Γ H E) in
/-- The honest members of `c` run one batch under the name. Each of its sums, of which there is one at least, is that of the parts of a group. Each caller
approves `m`. The members take the message, make the joint openings of an attempt and send their shares of its last vector. The vectors are those of an accepted attempt, and the stock verifier accepts its signature. -/
def Signs (c : Committee p) (key : Rho × Vec 6 Fq) (s1 : Vec 5 Fq) (m : Bytes) (log : List (Move p π × Sent p π)) (s : State p π) (name : Digest) : Prop :=
  ∃ (r : Γ.Ready Fq) (os : List (List Fq)) (σ : Sig) (U : View p) (P : List Fq[X]) (num : Party p → ℕ),
    (Γ.finish H (E key.1) key.2 s1 r (muOf H (.of (key.1, E key.1) key.2) m)).run = (os ++ [P.map (eval 0)], some σ) ∧
    Valid H (key.1, E key.1) key.2 m σ ∧ (∀ x ∈ P, x.natDegree ≤ c.f) ∧ (∃ o, .sums o ∈ U) ∧
    (∀ o, .sums o ∈ U → Parted num (honest c) c.f log o) ∧ ∀ j ∈ honest c, ∃ x y y', (.approve (num j) m, y) ∈ log ∧ (.release (num j), y') ∈ log ∧
      y'.values = P.map (eval (c.point j)) ∧ s.procs[num j]? = some x ∧ x.party = j ∧ x.duty.job = .sign name 0 1 ∧
      x.seen.map (·.rest) = some (U ++ [.message m] ++ (.echoed :: os.map .shown) ++ [.told])
theorem Holds.signs (G : Γ.Good) (hΓ : 0 < Γ.len) (h : Holds c o k K) (fit : k.fit) (q : k.record.com.T ≤ #(honest k.record.com))
    (cap : #(honest k.record.com) ≤ k.record.com.T + k.record.com.f) {r}
    (rows : min p.rows (p.used (some (Nat.pair (setting (.sign k.name 0 1) k.record.com k.record.com) 0)) #(honest k.record.com)) = r)
    (room : 2944 + Γ.len ≤ r * (#(honest k.record.com) - k.record.com.f)) (hl : c.s.procs.length + #(honest k.record.com) ≤ p.procs)
    {J τ} (tapes : Tapes w J k.record.com r fun y => nth τ (y - 2944)) (hJ : ∀ M O, w.hash (.list (w.signing k).task M O) ∈ J) {s1 m a os last σ}
    (A : Attempt p Γ H E (k.rho, k.t) s1 m τ a os last σ) (hs1 : (fun i => (K i).eval 0) = s1) :
    ∃ c', After (68 * #(honest k.record.com)) {x | ¬ x.breaks} c c' ∧ c'.s.disk = c.s.disk ∧
      Signs Γ H E k.record.com (k.rho, k.t) s1 m c'.log c'.s k.name ∧ c'.s.Excused k.root m := by
  obtain ⟨slot, c₀, a₀, ok, s₀, d₀, -, at₀⟩ := begin c (w.signing k) (X := ∅) ⟨empty_subset _, q, cap⟩ K h.seeded h.listed h.purpose h.low hl
    fun i hi a ha => h.enlists_sign hi ha
  set B := w.whole (w.signing k) c.s ∅ o slot K
  have hs : B.Signing := ⟨_, _, _, rfl⟩
  have hr : B.rows = r := rows ▸ congrArg (fun n => min p.rows (p.used _ n)) (congrArg card (Finset.ext fun i => by
    rw [mem_filter, and_iff_right (mem_univ _)]; exact listing_some.trans (by rw [union_empty]; rfl)))
  have hτ := tapes.2 B _ (hJ _ _) rfl hr rfl ok
  have hg (U) : w.g (.coin (B.view w U)) = .of 1 := tapes.1 _
  have hn : 2944 + Γ.len ≤ B.size := room.trans_eq (congrArg (· * _) hr.symm)
  obtain ⟨u, hu, sum, ten, rounds⟩ := A.prepared
  have hall : (prepareAll Γ (E k.rho) 1 fun x => (B.tape w x).eval 0).run = (u, [.ret (some a)]) := by
    have : (fun i : Fin Γ.len => (B.tape w (2944 + Γ.len * 0 + i)).eval 0) = τ := funext fun i => by
      rw [hτ _ (by have := i.2; omega)]; beta_reduce
      rw [show 2944 + Γ.len * 0 + i.val - 2944 = i.val by omega, nth_val]
    show (Engine.together true Γ.rounds [Γ.prepare (E k.rho) fun i : Fin Γ.len => (B.tape w (2944 + Γ.len * 0 + i)).eval 0]).run = _
    rw [this, together_one _ (by rw [hu]; exact ten.trans_le rounds), hu]
  have hB : min 1 ((B.size - 2944) / Γ.len) = 1 := min_eq_left ((Nat.le_div_iff_mul_le hΓ).2 (by omega))
  obtain ⟨c₁, U, sd₁, y₁, d₁, h1, h2, pt, one⟩ := to_lock G hg ok at₀ (d := prepareAll Γ (E k.rho) 1 fun x => (B.tape w x).eval 0)
    (rest := fun left => spend Γ H (.of (k.rho, E k.rho) k.t) k.t s1 0 2 none (readyIn left)) (by
      refine (if_pos (show 2944 ≤ B.size by omega)).trans ?_
      rw [hB, Engine.sign_eq, ← hs1]; rfl) (by rw [hall]; exact sum) (by rw [hall]; exact ten.le)
  rw [hall] at h1 one
  replace h1 : (B.plan w Γ H E U).1.map (eval 0) = spend Γ H (.of (k.rho, E k.rho) k.t) k.t s1 0 2 none [a] := h1
  obtain ⟨pth, y, f⟩ := A.path (B.plan w Γ H E U).2
  rw [← h1] at pth f
  obtain ⟨d, hd⟩ : ∃ d, (B.plan w Γ H E U).1 = .ask d := by
    obtain ⟨x, e⟩ := pth.1
    generalize (B.plan w Γ H E U).1 = d at e
    cases d <;> first | exact ⟨_, rfl⟩ | cases e
  obtain ⟨c₂, y₂, d₂, yes⟩ := all_message G y₁.here hs hd m
  obtain ⟨c₃, sd₃, y₃, d₃, -⟩ := follow G hg (.echoed :: os.map .shown) (ok.mono (y₁.trans y₂).after.book) y₂.here
    (by simpa only [plan_snoc, Plan.after_map] using pth.2) (by
      rintro e (_ | ⟨_, he⟩); · trivial
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; trivial) (.inr hs) (by simp)
  have e1 := (plan_append (w := w) (Γ := Γ) (H := H) (E := E) (B := B) U (.message m :: .echoed :: os.map .shown)).1.trans f
  rw [show U ++ _ = U ++ [.message m] ++ (.echoed :: os.map .shown) by simp] at e1
  have low := plan_low (H := H) (E := E) G ok (U ++ [.message m] ++ (.echoed :: os.map .shown))
  generalize hP : (B.plan w Γ H E (U ++ [.message m] ++ (.echoed :: os.map .shown))).1 = x at e1 low
  obtain ⟨P, x, rfl⟩ : ∃ v d', x = .tell v d' := by cases x <;> first | exact ⟨_, _, rfl⟩ | cases e1
  obtain ⟨c₄, y₄, d₄, sent⟩ := group (fun _ => rfl) (fun j => .release (B.num j)) (fun _ => [])
    (fun j y _ _ => y.values = P.map (eval (B.com.point j))) (fun _ _ _ _ _ _ z => z) y₃.here fun j hj _ c' x _ e =>
      step_tell G e hs (place_is G j hP _) (fun i => P.map (eval (B.com.point i))) rfl
  have late := (y₃.trans y₄).after
  have disk : c₄.s.disk = c.s.disk := by rw [d₄, d₃, d₂, d₁, d₀, Keyed.Witness.flat_nil, List.append_nil]
  obtain ⟨j₀, hj₀⟩ : (honest k.record.com).Nonempty := card_pos.1 (by have := h.listed.ok.2.1; omega)
  refine ⟨c₄, ((a₀.trans (y₁.trans y₂).after).trans late).mono ?_ ?_, disk, ⟨a, os, σ, U, P, B.num, (Plan.tell.inj e1).1 ▸ A.opens, A.valid, low.1,
    ⟨_, one _ (List.head?_eq_some_head (l := u) (by rintro rfl; cases ten))⟩, fun o ho => (pt o ho).mono (y₂.after.trans late), fun j hj => ?_⟩,
    entry k K j₀, disk ▸ List.mem_of_find?_eq_some (h.stored hj₀), rfl, fit, q.trans ((card_le_card fun j hj => ?_).trans le_add_self)⟩
  · have := Nat.mul_le_mul_left (2 * #B.D) (show (Event.echoed :: os.map .shown : View p).length ≤ 4 by have := A.few; simp; omega)
    change 3 * #B.D + (2 * #B.D * 27 + 2 * #B.D) + (_ + #B.D) ≤ 68 * #B.D
    omega
  · rintro _ ⟨_, _, -, rfl⟩ x; exact nomatch x.1
  · obtain ⟨y', lg, e⟩ := sent j hj
    obtain ⟨y, lg'⟩ := (yes j hj).1
    exact ⟨_, y, y', late.logged lg', lg, e, y₄.here j hj, rfl, rfl, rfl⟩
  · exact mem_filter.2 ⟨(mem_honest.1 hj).1, late.kept (yes j hj).2⟩

/-! ## At ten parties -/
/-- Witness, for short and for wide masks, any key and any message. The parties make the key at 3 of 4 and move it to a record at 5 of 6. The five
honest newcomers then sign under the new name, with sums from their parts, on a message that their callers approve, and these approvals excuse it. -/
theorem signs {Γ} (hΓ : Γ ∈ [gyre, band]) {z : Seeds (ten Γ).N π} (hz : Fine z) (hi : z.public.Injective) (hs : 8 ≤ π.slots) {e : π.kem.EK}
    (he : ∀ a, (z.kem a).1 ≠ e) (κ : KeyDraw) (ideal : Prop) (enc mat H E m) : ∃ l : List (Move (ten Γ) π), l.length ≤ 566 ∧
      0 < chance (ten Γ).C ideal (watch Γ H E enc mat l fun log s => ∃ name, Stored E (κ.2.2, κ.key) first second s name ∧
        Signs Γ H E second (κ.2.2, image (E κ.2.2) κ.key) (modq κ.key.1) m log s name ∧ ∃ k ∈ s.disk, k.1.name = name ∧ s.Excused k.1.root m) := by
  obtain ⟨⟨G⟩, pos, len, τ, a, os, last, σ, A⟩ : Nonempty Γ.Good ∧ 0 < Γ.len ∧ Γ.len ≤ 155759 ∧
      ∃ τ r os last σ, Attempt (ten Γ) Γ H E (κ.2.2, image (E κ.2.2) κ.key) (modq κ.key.1) m τ r os last σ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
    rcases hΓ with rfl | rfl
    exacts [⟨⟨gyreGood⟩, by decide, by decide, attempt_short H E κ m⟩, ⟨⟨Band.Engine.good⟩, by decide, by decide, attempt_wide H E κ m⟩]
  obtain ⟨w, rfl, rfl, rfl, rfl, c, name, n, car, -, -, ⟨o, k, K, hold, rfl, com, fit, key, zero, procs⟩, J, tapes, hJ⟩ :=
    run G hz (show 2 ^ 23 + 16 ≤ 2 ^ 25 by decide) (both_ten hs) (seated_ten hi) κ he (fun a x => (he a x).elim) ideal enc mat H E
      ((2944 + 1 * Γ.len) ⌈/⌉ (5 - 2)) fun y => nth τ (y - 2944)
  rw [honest_first] at procs
  rw [honest_first, honest_second] at n
  have five : #(honest k.record.com) = 5 := com ▸ honest_second
  obtain ⟨c', after, disk, sg, ex⟩ := hold.signs G pos fit (by rw [five, com]; rfl) (by rw [five, com]; exact (by decide : 5 ≤ 5 + 2))
    (r := (2944 + 1 * Γ.len) ⌈/⌉ (5 - 2)) (by
      rw [five, com, show (ten Γ).used = coded Γ from rfl, coded_sign]
      exact min_eq_right ((ceilDiv_le_iff_le_mul (show 0 < 5 - 2 by decide)).2 (show 2944 + 1 * Γ.len ≤ (5 - 2) * 2 ^ 23 by omega)))
    (by rw [five, com]; exact (show 2944 + Γ.len ≤ 2944 + 1 * Γ.len by omega).trans (ceil_room (show 0 < 5 - 2 by decide) le_rfl))
    (by rw [five, procs]) (com ▸ tapes) (fun _ _ => hJ ..) (key ▸ A) zero
  obtain ⟨l, lg, len'⟩ := after.log
  obtain ⟨j, hj⟩ : (honest k.record.com).Nonempty := card_pos.1 (by omega)
  obtain ⟨k₁, k₂, K₁, K₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ⟨x, hx, h15⟩, h16⟩ := car.1
  refine ⟨_, by rw [List.length_map, lg, List.length_append]; omega, c'.watch hz.drawn ⟨k.name, ⟨k₁, k₂, K₁, K₂, disk ▸ h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, h12, h13, h14, ⟨x, after.old hx, h15⟩, fun x hx => (after.new x hx).elim (h16 x) id⟩, com ▸ key ▸ sg,
    entry k K j, disk ▸ List.mem_of_find?_eq_some (hold.stored hj), rfl, ex⟩⟩
/-- The witness on the toy primitives, with no premise left. -/
theorem toy_signs {Γ} (hΓ : Γ ∈ [gyre, band]) (κ : KeyDraw) (ideal : Prop) (enc mat H E m) : ∃ l : List (Move (ten Γ) (toy 8)),
    0 < chance (ten Γ).C ideal (watch Γ H E enc mat l fun log s => ∃ name, Stored E (κ.2.2, κ.key) first second s name ∧
      Signs Γ H E second (κ.2.2, image (E κ.2.2) κ.key) (modq κ.key.1) m log s name ∧ ∃ k ∈ s.disk, k.1.name = name ∧ s.Excused k.1.root m) :=
  (signs hΓ (toy_fine (by decide) (show 6 ≤ 128 by decide)) (toy_apart (show 10 ≤ 256 by decide)) le_rfl (toy_other (by decide) _) κ ideal enc mat H E m).imp fun _ h => h.2
end Gyre.Records.Typed.Witness
