import LargeTables.Proof.Signer.Honest.Rounds

/-! # One list, whole -/
noncomputable section
namespace LargeTables.Signer.Honest
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
variable {p : Profile} {α : Type} {H : Bytes → Out} {key : Key} {G : Guide p} {V : Vault p} {l : Listing p}
  {C : Finset p.Party} {Q : ℕ} {g : Draws p} {B₀ : Book p} {s : Book p × Vault p}

variable (H key G V l C B₀) in
/-- What serving a list gives. -/
def Served (sums : List Sums) (o : Option Result) (t : Book p × Vault p) : Prop :=
  (¬ Full H key G V l ∧ o = none ∧ ∀ i < l.positions.length, Drawn V l t.2 i) ∨
  (Full H key G V l ∧ (∀ i < l.positions.length, Drawn V l t.2 i) ∧ ((o = none ∧ ∀ i < l.positions.length, ¬ PassAt H key G V l i) ∨
    ∃ i x j, Chosen H key G V l i x j ∧ PassAt H key G V l i ∧ (∀ i' < i, ¬ PassAt H key G V l i') ∧ Frame (l.signers \ C) B₀ t.1 ∧
    (p.chain → ∀ j ∈ l.signers \ C, t.1.mark j = after l i (B₀.mark j)) ∧
    let σ := sigAt H key V l x (plusAt G V l i) j (sums.getD x.attempt 0)
    o = some ⟨i, σ, if Valid H key.pub.pk l.msg σ then some σ else none⟩))
variable (C) in
/-- The last part of a list, after the requests. -/
def finish (k : Public) (sums : List Sums) (l : Listing p) (toss : p.Toss) : Option (ℕ × Vec 5 Fq) → Adversary p (Option Result)
  | none => pure none
  | some (i, z) => do
    (l.signers \ C).toList.forM fun j => ask (.reclaim j l.coin i)
    let some x := l.positions[i]? | pure none
    let y ← ask (.plus toss l i); let mu ← digest hashed k.pk l.msg
    let h ← each 16 fun j => challengeOf hashed mu (p.base.candidate k.1.2 x.commit y j)
    let some j := firstRank fun j => (h j).2 | pure none
    let σ := p.base.assemble k x y j (h j).1 (h j).2 (sums.getD x.attempt 0).1 z
    pure (some ⟨i, σ, if ← accepts hashed 55 k.pk l.msg σ then some σ else none⟩)
theorem serveList_eq (k : Public) (sums : List Sums) (l : Listing p) (plan : List ℕ) : serveList C k sums l plan =
    ((l.signers \ C).toList.mapM fun j => ask (.list j l)) >>= fun o => let toss := (o.getLastD none).join.getD default
      ((l.signers \ C).toList.mapM fun j => ask (.number j l.coin toss)) >>= fun o =>
        releases (l.signers \ C).toList l.coin (((o.getLastD none).bind (·.2)).getD []) plan 0 >>= finish C k sums l toss := by
  refine congrArg _ (funext fun o => congrArg _ (funext fun o => congrArg _ (funext fun r => ?_)))
  rcases r with _ | ⟨i, z⟩ <;> rfl
theorem finish_late (k : Public) (sums : List Sums) (l : Listing p) (toss r) : Only Late (finish C k sums l toss r) := by
  have hs (x) : Only Late (hashed (p := p) x) := only_call trivial
  rcases r with _ | ⟨i, z⟩
  · trivial
  simp only [finish, challengeOf, digest, accepts, verify, recompute]
  refine only_bind (only_forM (fun j => show Only Late (ask (.reclaim j l.coin _)) from only_call trivial) _) fun _ => ?_
  split
  · next x e =>
    refine only_bind (only_call trivial) fun _ => only_bind (only_bind (hs _) fun _ => only_bind (hs _) fun _ => trivial) fun _ =>
      only_bind (only_each fun _ => only_bind (hs _) fun _ => only_bind (hs _) fun _ => trivial) fun _ => ?_
    split
    · repeat first | exact trivial | exact hs _ | refine only_bind ?_ fun _ => ?_
    · trivial
  · trivial
theorem rest_late (k : Public) (sums : List Sums) (l : Listing p) (plan : List ℕ) (toss : p.Toss) :
    Only Late (((l.signers \ C).toList.mapM fun j => ask (.number j l.coin toss)) >>= fun o =>
      releases (l.signers \ C).toList l.coin (((o.getLastD none).bind (·.2)).getD []) plan 0 >>= finish C k sums l toss) :=
  only_bind (only_mapM (fun j => show Only Late (ask (.number j l.coin toss)) from only_call trivial) _) fun _ =>
    only_bind (releases_late ..) (finish_late _ _ _ _)
theorem serve_late (k : Public) (sums : List Sums) (l : Listing p) (plan : List ℕ) : Only Late (serveList C k sums l plan) := by
  rw [serveList_eq]
  exact only_bind (only_mapM (fun j => show Only Late (ask (.list j l)) from only_call trivial) _) fun _ => rest_late ..
theorem serve_run (h : Ready key l C B₀) (sums : List Sums) (plan : List ℕ) (hp : plan.sum = l.positions.length) :
    All H key C Q G g (serveList C key.pub sums l plan) (B₀, V) fun o t => l.msg ∈ t.1.signed ∧ Served H key G V l C B₀ sums o t := by
  rw [serveList_eq]
  refine ((list_round h).and (.late (only_mapM (fun j => show Only Late (ask (.list j l)) from only_call trivial) _) _)).bind
    fun o s ⟨⟨e, fr, loc, op, sg, toss⟩, kp⟩ => ?_
  refine (?_ : ∀ κ, κ = V.coins l.coin → All H key C Q G g (((l.signers \ C).toList.mapM fun j => ask (.number j l.coin κ)) >>= fun o =>
    releases (l.signers \ C).toList l.coin (((o.getLastD none).bind (·.2)).getD []) plan 0 >>= finish C key.pub sums l κ) s _) _ toss
  rintro _ rfl
  refine ((All.late (rest_late ..) s).mono fun _ _ k => k.signed sg).and ?_
  by_cases full : Full H key G V l
  swap
  · refine ((number_closed h.key full fr.key loc op).and (number_drawn (fr.key.trans h.key) h.some loc)).bind fun o t ⟨c, dr⟩ =>
      ((releases_closed h.key c _ _ _).and (.late (releases_late ..) _)).bind fun r u ⟨e, k⟩ => ?_
    subst e
    exact .pure (.inl ⟨full, rfl, fun i hi => k.drawn _ (dr i hi)⟩)
  refine (number_round h.key h.some full kp fr loc op).bind fun o s ⟨ph, D⟩ => ?_
  rw [D]
  refine (releases_run h.key h.some h.form.2.2.1 plan (counts := []) ph (by simpa using hp) (by simp)).bind fun r t x => ?_
  rcases x with ⟨rfl, x⟩ | ⟨i, rfl, x⟩
  · exact .pure (.inr ⟨full, fun i hi => (x i hi).2, .inl ⟨rfl, fun i hi => (x i hi).1⟩⟩)
  rw [finish]
  refine (reclaim_round h.key x).bind fun _ u ⟨a, fr, m⟩ => ?_
  obtain ⟨pa, no, counts, hi, ph⟩ := x
  have le := ph.le.1
  obtain ⟨y, j, c⟩ := chosen_of (full i (by omega))
  simp only [c.1]
  refine All.bind (M := fun z w => z = plusAt G V l i ∧ w.1 = u.1 ∧ ∀ i' < l.positions.length, Drawn V l w.2 i') (.ask (fr.key.trans h.key) fun r hr => ?_)
    fun z w ⟨e, b, dr⟩ => ?_
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    have k := quiet_keeps u.1 (c := vault (.plus (V.coins l.coin) l i)) (only_call trivial) _ z hz
    rw [law_vault] at hz
    exact ⟨by rw [(PMF.mem_support_pure_iff _ _).1 hz]; rfl, rfl, fun i' h' => k.drawn _ (a ▸ ph.drawn i' h')⟩
  subst e
  refine .det (law_digest law_hashed ..) (.det (law_each (a := fun j => (hashAt H key l y (plusAt G V l i) j, chalAt H key l y (plusAt G V l i) j))
    fun j => by rw [law_challenge law_hashed]; simp only [chalAt, hashAt, commitment, Key.pub]) ?_)
  simp only [c.2]
  have z : zAt H key G V l i = V.masks y.attempt + modq (scale (chalAt H key l y (plusAt G V l i) j) key.2.1) := by simp only [zAt, c.1, c.c, Option.elim_some]
  obtain ⟨v, e, hv⟩ := law_accepts (H := H) (key := key) (C := C) (Q := Q) (G := G) (g := g) key.pub.pk l.msg
    (sigAt H key V l y (plusAt G V l i) j (sums.getD y.attempt 0)) w
  obtain rfl := propext hv
  rw [z]
  refine .det e (.pure (.inr ⟨full, dr, .inr ⟨i, y, j, c, pa, no, b ▸ fr, b ▸ m, rfl⟩⟩))

end LargeTables.Signer.Honest
