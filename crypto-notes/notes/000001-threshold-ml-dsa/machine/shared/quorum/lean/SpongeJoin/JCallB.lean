import Moulin.JCallB
import SpongeJoin.JCallA
/-! What depends on ML-KEM or on the pad in Moulin/JCallB, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {L : Lim} {Ω : Pt → Big} {E : Env} {U : Setup} {b b' : BK} {P Q : SP}

variable {H : Hs}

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
end Threshold.Moulin.Ora
