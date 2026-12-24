import Moulin.JCallA
import Model.SK.Fair2
/-! Processes of the model as processes of the specification with handles; tags and the seal. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {L : Lim} {Ω : Pt → Big} {E : Env} {U : Setup} {b b' : BK} {P Q : SP}

structure Hs where
  cts : List (Place × Bytes × Nat)
  sv : Nat
  old : Option Y
  pk : Place → Nat
  rk : List (Place × Nat)
  seeds : List Nat
  sk : Nat
  psk : List Nat := []
/-- The process of the model with the handles H. -/
def lift (P : SP) (H : Hs) : RProc K :=
  { p := P.p, hd := P.hd, name := P.name, i := P.i, nonce := P.nonce, cts := H.cts, sv := H.sv, share := P.share, old := H.old, pk := H.pk
    rk := H.rk, seeds := H.seeds, rid := P.rid, rc := P.rc, th := P.th, sk := H.sk, round := P.round, ω := P.ω, t := P.t, dead := P.dead
    cs := P.cs, out := P.out, sent := P.sent, key := P.key, st := P.st, unused := P.unused, phases := P.phases, wh := P.wh, psk := H.psk }
variable {H : Hs}
theorem Box.eq_lift {rp : RProc K} (h : Box U b rp P) : ∃ H, rp = lift P H := by
  refine ⟨⟨rp.cts, rp.sv, rp.old, rp.pk, rp.rk, rp.seeds, rp.sk, rp.psk⟩, ?_⟩
  have e := h.same
  cases rp
  dsimp only at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl
theorem same_lift (P : SP) (H : Hs) : let rp := lift P H
    rp.p = P.p ∧ rp.hd = P.hd ∧ rp.name = P.name ∧ rp.i = P.i ∧ rp.nonce = P.nonce ∧ rp.share = P.share ∧ rp.rid = P.rid ∧
    rp.rc = P.rc ∧ rp.th = P.th ∧ rp.round = P.round ∧ rp.ω = P.ω ∧ rp.t = P.t ∧ rp.dead = P.dead ∧ rp.cs = P.cs ∧ rp.out = P.out ∧
    rp.sent = P.sent ∧ rp.key = P.key ∧ rp.st = P.st ∧ rp.unused = P.unused ∧ rp.phases = P.phases ∧ rp.wh = P.wh :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Box.grow {rp : RProc K} (h : Box U b rp P) (g : Ext b b') : Box U b' rp P where
  same := h.same
  cts := ⟨(List.map_congr_left fun x hx => by rw [g.val (h.cts.2 x hx)]).trans h.cts.1, fun x hx => g.lt (h.cts.2 x hx)⟩
  sv := h.sv.ext g
  sk := fun c => (h.sk c).ext g
  rk := ⟨(List.map_congr_left fun x hx => by rw [g.val (h.rk.2 x hx)]).trans h.rk.1, fun x hx => g.lt (h.rk.2 x hx)⟩
  seeds := ⟨(List.map_congr_left fun x hx => g.val (h.seeds.2 x hx)).trans h.seeds.1, fun x hx => g.lt (h.seeds.2 x hx)⟩
  pk := fun j a c d => (h.pk j a c d).ext g
  dk := let ⟨e, x⟩ := h.dk; ⟨e, g.keys _ _ x⟩
  psk := ⟨(List.map_congr_left fun x hx => g.val (h.psk.2 x hx)).trans h.psk.1, fun x hx => g.lt (h.psk.2 x hx)⟩
theorem DiskBox.grow {p : Party} {d : RDisk} {x : File} (h : DiskBox U b p d x) (g : Ext b b') : DiskBox U b' p d x :=
  ⟨h.same, fun j a c => (h.pk j a c).ext g⟩
/-- Q differs from P in no key but the sum. -/
def SameKeys (P Q : SP) : Prop := Q.p = P.p ∧ Q.hd = P.hd ∧ Q.i = P.i ∧ Q.cts = P.cts ∧ Q.sv = P.sv ∧ Q.rk = P.rk ∧ Q.seeds = P.seeds ∧
  Q.pk = P.pk ∧ Q.dk = P.dk ∧ Q.rid = P.rid ∧ Q.name = P.name
theorem Box.keep' (h : Box U b (lift P H) P) (e : SameKeys P Q) (sk : Nat) (hk : 3 ≤ Q.round → At b sk Q.sk) (psk : List Nat)
    (hp : psk.map b.1.val = Q.psk ∧ ∀ x ∈ psk, x < b.1.vals.length) : Box U b (lift Q { H with sk := sk, psk := psk }) Q := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -⟩ := e
  exact ⟨same_lift .., e4 ▸ h.cts, e5 ▸ h.sv, hk, e6 ▸ h.rk, e7 ▸ h.seeds, by rw [e2, e3, e8, e10]; exact h.pk, by rw [e1, e9]; exact h.dk, hp⟩
theorem Box.keep (h : Box U b (lift P H) P) (e : SameKeys P Q) (sk : Nat) (hk : 3 ≤ Q.round → At b sk Q.sk) (hp : Q.psk = P.psk := by rfl) :
    Box U b (lift Q { H with sk := sk }) Q := h.keep' e sk hk H.psk (hp ▸ h.psk)
/-- Q differs from P in no key, and not in the round. -/
theorem Box.alike (h : Box U b (lift P H) P) (e : SameKeys P Q) (hr : Q.round = P.round) (hs : Q.sk = P.sk) (hp : Q.psk = P.psk := by rfl) :
    Box U b (lift Q H) Q := h.keep e H.sk (by rw [hr, hs]; exact h.sk) hp
/-- The store holds the pairwise keys toward all other places. -/
def Keyed (U : Setup) (b : BK) (P : SP) (H : Hs) : Prop := ∀ j ∈ (U.par P.hd).places, j ≠ P.i → At b (H.pk j) (P.pk j)
theorem Box.keyed (h : Box U b (lift P H) P) (hr : P.rid.isSome) : Keyed U b P H := fun j a c => h.pk j a c (.inl hr)
theorem Keyed.grow (h : Keyed U b P H) (g : Grows b b') : Keyed U b' P H := fun j a c => (h j a c).ext g.ext
theorem S_sub' (R : Par) : R.S ⊆ R.places := List.subset_append_left _ _
theorem N_sub' (R : Par) : R.N ⊆ R.places := List.subset_append_right _ _
theorem G_sub (U : Setup) (P : SP) : (P.at U).G ⊆ (U.par P.hd).places := by
  show (if _ then _ else _) ⊆ _
  split
  · exact N_sub' _
  · exact S_sub' _
theorem peers_sub {hd : E2E.Head} {i j : Place} {r : Nat} (h : j ∈ peers U hd i r) : j ∈ (U.par hd).places ∧ j ≠ i := by
  have a := List.mem_filter.1 h
  refine ⟨?_, of_decide_eq_true a.2⟩
  have c := a.1
  unfold listed at c
  split at c
  · exact N_sub' _ c
  · split at c
    · exact S_sub' _ c
    · exact c
theorem find_zip {α β : Type} [DecidableEq α] (l : List α) (g : α → β) (j : α) :
    ((l.zip (l.map g)).find? fun x => x.1 = j).map (·.2) = if j ∈ l then some (g j) else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases e : a = j
    · subst e; simp
    · simp only [e, decide_false, ih, List.mem_cons, show ¬ j = a from fun c => e c.symm, false_or]

theorem v_mkTags {pk : Place → Nat} (th : Y) (l : List (Tn × Place × Vec)) (hk : ∀ x ∈ l, At b (pk x.2.1) (P.pk x.2.1)) :
    Val L Ω (RO.mkTags pk P.i th l) b (Spec.mkTags (opsOf Ω E) P th l) :=
  Yields.eachv l fun x hx _ g => (v_eval (E := E) ((hk x hx).ext g.ext) _).mapv
theorem v_tagsFor (hk : Keyed U b P H) (th : Y) (nm : Tn) (x : Place → Vec) :
    Val L Ω (RO.tagsFor U (lift P H) th nm x) b (Spec.tagsFor (opsOf Ω E) U P th nm x) :=
  v_mkTags (P := P) th _ fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact hk j (G_sub U P (List.mem_filter.1 hj).1) (of_decide_eq_true (List.mem_filter.1 hj).2)
theorem v_checks (hk : Keyed U b P H) (th : Y) (nm : Tn) {snd : List Place} (hs : snd ⊆ (U.par P.hd).places) (e : Place → Vec)
    (tags : Place → Bytes) : Val L Ω (RO.checks H.pk P.i th nm snd e tags) b (Spec.checks (opsOf Ω E) P th nm snd e tags) := by
  refine (Yields.eachv (g := fun j => decide (tags j = tag (opsOf Ω E) P th nm j P.i j (e j))) _ fun j hj _ g =>
    v_check (E := E) ((hk j (hs (List.mem_filter.1 hj).1) (of_decide_eq_true (List.mem_filter.1 hj).2)).ext g.ext) _ _ _).map ?_
  rintro _ _ _ rfl
  funext j
  have := find_zip (snd.filter (· ≠ P.i)) (fun j => decide (tags j = tag (opsOf Ω E) P th nm j P.i j (e j))) j
  refine (congrArg (fun x : Option Bool => x.getD false) this).trans ?_
  unfold Spec.checks
  by_cases c : j ∈ snd ∧ j ≠ P.i
  · rw [if_pos (List.mem_filter.2 ⟨c.1, decide_eq_true c.2⟩)]; simp [c.1, c.2]
  · rw [if_neg fun d => c ⟨(List.mem_filter.1 d).1, of_decide_eq_true (List.mem_filter.1 d).2⟩]
    exact (decide_eq_false fun d => c ⟨d.1, d.2.1⟩).symm
theorem v_tagHashes {G : List Place} (hk : ∀ j ∈ G, At b (H.pk j) (P.pk j)) (y : Y) (w : Wt) :
    Val L Ω (RO.tagHashes (lift P H) y w G) b (Spec.tagHashes (opsOf Ω E) P y w G) :=
  Yields.eachv G fun j hj _ g => (y_derive (E := E) ((hk j hj).ext g.ext) _).bind fun _ _ _ a => (v_eval (E := E) a.1 _).mapv
theorem y_wrap {G : List Place} (hk : ∀ j ∈ G, At b (H.pk j) (P.pk j)) (y : Y) (w : Wt) (m : Inner) {hs : List Nat} {keys : List Bytes}
    (h1 : ∀ x ∈ hs, x < b.1.vals.length) (h2 : hs.map b.1.val = keys) (Z : List Place) :
    Yields L Ω (RO.wrap (lift P H) y w G m hs) b fun r b' => At b' r.2.1 (sumKey (opsOf Ω E) P y w G) ∧
      RAns.sealed r.1 (Spec.tagHashes (opsOf Ω E) P y w Z) r.2.2 = sealed (opsOf Ω E) P y w G Z m keys := by
  refine (Yields.eachv (g := fun j => (j, derive (opsOf Ω E) (P.pk j) (.vtag P.i j y w))) G fun j hj _ g =>
    (v_eval (E := E) ((hk j hj).ext g.ext) _).mapv).bindv fun b1 g1 => ?_
  refine (y_vkey (E := E) y P.i w _).bind fun sk b2 g2 a => ?_
  have e : (G.map fun j => (j, H.pk j)).map (fun x => derive (opsOf Ω E) (b1.1.val x.2) (.vtag x.1 P.i y w)) =
      G.map fun j => derive (opsOf Ω E) (P.pk j) (.vtag j P.i y w) := by
    rw [List.map_map]; exact List.map_congr_left fun j hj => by simp only [Function.comp, ((hk j hj).ext g1.ext).val]
  have a' : At b2 sk (sumKey (opsOf Ω E) P y w G) := by unfold sumKey; rw [← e]; exact a
  have k : hs.map b2.1.val = keys := (List.map_congr_left fun x hx => (g1.trans g2).ext.val (h1 x hx)).trans h2
  refine (v_seal (E := E) a' y P.i w m hs).map ?_
  rintro _ _ g3 rfl
  exact ⟨a'.ext g3.ext, by rw [k]; rfl⟩
theorem y_emit (hk : Keyed U b P H) (s : RWorld K) (h : Nat) (rid : Y) (m : Inner) {hs : List Nat} {keys : List Bytes}
    (h1 : ∀ x ∈ hs, x < b.1.vals.length) (h2 : hs.map b.1.val = keys) (file : Option File) :
    Yields L Ω (RO.emit U s h (lift P H) rid m hs) b fun x b' => let r := Spec.emit (opsOf Ω E) U P m keys file
      x.1 = r.1 ∧ ∃ sk, At b' sk r.2.1.sk ∧
        x.2 = { s.put h (lift r.2.1 { H with sk := sk }) with log := .tagged P.hd rid P.i (P.round + 1) P.th :: s.log } := by
  have k : ∀ j ∈ peers U P.hd P.i (P.round + 1), At b (H.pk j) (P.pk j) := fun j hj => hk j (peers_sub hj).1 (peers_sub hj).2
  refine (v_tagHashes (E := E) (G := if Spec.Leaves U P then peers U P.hd P.i (P.round + 1) else []) (fun j hj => ?_) P.th false).bindv
    fun b1 g1 => ?_
  · split at hj
    · exact k j hj
    · cases hj
  · refine (y_wrap (E := E) (fun j hj => (k j hj).ext g1.ext) P.th false m (fun x hx => g1.ext.lt (h1 x hx))
      ((List.map_congr_left fun x hx => g1.ext.val (h1 x hx)).trans h2)
      (if Spec.Leaves U P then peers U P.hd P.i (P.round + 1) else [])).map fun r b2 _ a => ⟨a.2, r.2.1, a.1, rfl⟩
theorem v_radmits {s : RWorld K} {k : Key} {nm : Y} {M : Bytes} (h : (P.p, ⟨nm, M, some P.hd.W⟩) ∈ s.appr) :
    Val L Ω (radmits s (lift P H) k nm M) b true := by
  have own : ∃ a, (P.p, a) ∈ s.appr ∧ a.name = nm ∧ a.M = M ∧ ∀ W, a.set = some W → W = P.hd.W :=
    ⟨_, h, rfl, rfl, fun _ e => (Option.some.inj e).symm⟩
  unfold radmits
  dsimp only
  split
  · exact (v_hashP (E := ⟨fun _ _ _ => 0, fun _ _ => 0⟩) _).map fun _ _ _ _ => by rw [decide_eq_true (by exact own)]; rfl
  · exact .ret (decide_eq_true own)
end Threshold.Moulin
