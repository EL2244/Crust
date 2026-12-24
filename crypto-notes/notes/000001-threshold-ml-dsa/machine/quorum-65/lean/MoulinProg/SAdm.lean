import MoulinProg.SBase
import Model.PA.Open2
import Kem.Facts
/-! Tasks that a start admits. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit)

theorem ofNat_val (d : Num) : Fin.ofNat (2 ^ 64) d.val = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
theorem comAt_val (d : Num) : comAt W d.val = W d := by
  rw [comAt, ofNat_val]
theorem setup_f (d : Num) : ((setup W h).com d).f = (W d).f ∧ ((setup W h).com d).N = (W d).N ∧ ((setup W h).com d).T = 2 * (W d).f + 1 := by
  have e : (setup W h).com d = cmtOf (W d) d := congrArg (cmtOf · d.val) (comAt_val d)
  rw [e]
  exact ⟨by show (2 * (W d).f + 1 - 1) / 2 = _; omega, rfl, rfl⟩
theorem setup_t (d : Num) : ((setup W h).com d).t = (W d).T := congrArg (fun c => (cmtOf c d.val).t) (comAt_val d)
theorem toFin_val {l : List Nat} (hl : ∀ x ∈ l, x < 128) : (toFin l).map (·.val) = l := by
  rw [toFin, List.map_map]
  exact (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (hl x hx)).trans (List.map_id' l)
theorem head_eq (d : Num) : Moulin.head W d = Moulin.le 8 d.val ++ [(W d).T, 192 + (W d).f, (W d).N, (W d).b] := rfl
theorem fit_nums {c : Moulin.Com} (g : c.Fit) : 1 ≤ c.f ∧ c.f < c.T ∧ c.T ≤ c.N ∧ 2 * c.f < c.N ∧ c.N ≤ 128 ∧ c.f < c.b ∧ (c.b ≤ c.T ∨ c.b ≤ 2 * c.f + 1) := by
  obtain ⟨a, b, e, k, -, l, m⟩ := g
  unfold Moulin.Com.least at e m
  omega
theorem bytes_app {a b : Bytes} (ha : IsBytes a) (hb : IsBytes b) : IsBytes (a ++ b) := fun x hx => (List.mem_append.1 hx).elim (ha x) (hb x)
theorem bytes_flat {α : Type} {l : List α} {g : α → Bytes} (hg : ∀ a ∈ l, IsBytes (g a)) : IsBytes (l.flatMap g) := fun x hx => by
  obtain ⟨a, ha, e⟩ := List.mem_flatMap.1 hx; exact hg a ha x e
theorem length_flat {α : Type} {l : List α} {g : α → Bytes} {n : Nat} (hg : ∀ a ∈ l, (g a).length = n) : (l.flatMap g).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hg a (List.mem_cons_self ..), ih fun b hb => hg b (List.mem_cons_of_mem _ hb), List.length_cons,
      Nat.mul_succ, Nat.add_comm]
theorem length_head (d : Num) : (Moulin.head W d).length = 12 := by rw [head_eq, List.length_append, length_le]; rfl
include h in
theorem head_bytes (d : Num) : IsBytes (Moulin.head W d) := by
  obtain ⟨a, b, c, e, g, k, l⟩ := fit_nums (h d)
  refine bytes_app (le_bytes 8 _) fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  omega
theorem parties_val {c : Cmt} (hN : c.N ≤ 128) : c.parties.map (·.val) = List.range c.N := by
  have e : c.parties.map (·.val) = ((List.finRange 128).map (·.val)).filter (· < c.N) := by rw [List.filter_map]; rfl
  have r : (List.finRange 128).map (·.val) = List.range 128 := by decide +kernel
  rw [e, r, show 128 = c.N + (128 - c.N) by omega, List.range_add, List.filter_append, List.filter_eq_self.2 (by simp),
    List.filter_eq_nil_iff.2 (by simp), List.append_nil]
theorem W_eq {t : E2E.Head} (k : t.kind ≠ .batch) : t.W = t.S := if_neg fun c => k c.1
theorem places_val (U : Setup) (t : E2E.Head) : (U.par t).places.map (·.val) =
    t.S.map (·.val) ++ if t.kind = .reshare then (List.range (U.com t.newDesc).N).map (128 + ·) else [] := by
  by_cases k : t.kind = .reshare
  · have eN : (U.par t).N = (U.com t.newDesc).parties.map newId := if_pos k
    have eS : (U.par t).S = t.W.map oldId := rfl
    rw [if_pos k, Par.places, eN, eS, W_eq (by rw [k]; decide), List.map_append, List.map_map, List.map_map,
      ← parties_val (U.fit _).2.2.1, List.map_map]
    rfl
  · rw [if_neg k, PA.places_old U k, List.map_map, List.append_nil]; rfl
theorem length_S (U : Setup) (t : E2E.Head) : (U.par t).S.length = t.W.length ∧
    (U.par t).N.length = if t.kind = .reshare then (U.com t.newDesc).N else t.S.length - t.W.length := by
  refine ⟨List.length_map _, ?_⟩
  by_cases k : t.kind = .reshare
  · have eN : (U.par t).N = (U.com t.newDesc).parties.map newId := if_pos k
    have := congrArg List.length (parties_val (c := U.com t.newDesc) (U.fit _).2.2.1)
    rw [if_pos k, eN, List.length_map]
    simpa using this
  · have eN : (U.par t).N = (t.S.drop t.W.length).map oldId := if_neg k
    rw [if_neg k, eN, List.length_map, List.length_drop]
theorem idxOf_val (l : List Place) (i : Place) : l.idxOf i = (l.map (·.val)).idxOf i.val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases e : a = i
    · subst e; simp
    · have : ¬ a.val = i.val := fun c => e (Fin.ext c)
      rw [beq_eq_false_iff_ne.2 e, beq_eq_false_iff_ne.2 this]
theorem encQ_bytes (l : List Fq) : IsBytes (encQ l) := bytes_flat fun _ _ => le_bytes 3 _
theorem keyBytes_bytes (k : Key) : IsBytes (keyBytes k) ∧ (k.t.length = 1536 → (keyBytes k).length = 6560) ∧ k.pk.length = 1952 := by
  have l : k.pk.length = 1952 := by
    rw [Key.pk_eq, List.length_append, length_flat (n := 320) fun _ _ => Kem.length_bitPack 10 _]
    simp [rhoBytes, tab]
  refine ⟨bytes_app (OnLists.pkEncode_lt _ _) (encQ_bytes _), fun e => ?_, l⟩
  rw [keyBytes, List.length_append, l, length_encQ, e]
theorem has_flat {ek : Nat → Bytes} {a : Vec} {m : Nat} : ∀ {n x : Nat}, (∀ j, j < n → (ek j).length = m) → Has a x ((List.range n).flatMap ek) →
    ∀ j, j < n → Has a (x + m * j) (ek j)
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, x, he, hs, j, hj => by
    rw [flatMap_range_succ, Has.append, length_flat (n := m) fun k hk => he k (by have := List.mem_range.1 hk; omega), List.length_range] at hs
    by_cases c : j = n
    · exact c ▸ hs.2
    · exact has_flat (fun k hk => he k (by omega)) hs.1 j (by omega)
include h in
/-- Slot j of a description. -/
theorem comDescr_at {d : Num} {ek : Nat → Bytes} (he : ∀ j, j < (W d).N → Octs 1184 (ek j)) :
    (comDescrOf W d ek).length = 12 + 1184 * (W d).N ∧ IsBytes (comDescrOf W d ek) ∧
    ∀ (a : Vec) x, Has a x (comDescrOf W d ek) → Has a x (Moulin.head W d) ∧ ∀ j, j < (W d).N → Has a (x + 12 + 1184 * j) (ek j) := by
  refine ⟨?_, bytes_app (head_bytes h d) (bytes_flat fun j hj => (he j (List.mem_range.1 hj)).2), fun a x hx => ?_⟩
  · rw [comDescrOf, List.length_append, length_head, length_flat fun j hj => (he j (List.mem_range.1 hj)).1, List.length_range]
  · rw [comDescrOf, Has.append, length_head] at hx
    exact ⟨hx.1, has_flat (fun j hj => (he j hj).1) hx.2⟩
theorem fileSec_bytes {p : Party} {y : File} (hy : FileOk W p y) : IsBytes (fileSec W p y) ∧ (fileSec W p y).length = 25280 := by
  have o : ∀ j : Fin 128, Octs 64 (if j.val < (comAt W p.1).N ∧ j ≠ p.2 then y.pk (oldId j) else List.replicate 64 0) := fun j => by
    split
    · next c => exact hy.pk j c.1 c.2
    · exact ⟨List.length_replicate, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide⟩
  refine ⟨bytes_app (bytes_app (encZ_P _ ▸ encZ_bytes _) (encQ_bytes _)) (bytes_flat fun j _ => (o j).2), ?_⟩
  rw [fileSec, List.length_append, length_body, hy.share.1, hy.share.2, length_flat fun j _ => (o j).1, List.length_finRange]
  decide
theorem mem_old {l : List (Fin 128)} {j : Fin 128} : oldId j ∈ l.map oldId ↔ j ∈ l :=
  ⟨fun c => by obtain ⟨a, ha, e⟩ := List.mem_map.1 c; exact PA.oldId_inj e ▸ ha, fun c => List.mem_map.2 ⟨j, c, rfl⟩⟩
theorem newId_inj {a b : Fin 128} (e : newId a = newId b) : a = b :=
  Fin.ext (by have : 128 + a.val = 128 + b.val := congrArg Fin.val e; omega)
theorem mem_new {l : List (Fin 128)} {j : Fin 128} : newId j ∈ l.map newId ↔ j ∈ l :=
  ⟨fun c => by obtain ⟨a, ha, e⟩ := List.mem_map.1 c; exact newId_inj e ▸ ha, fun c => List.mem_map.2 ⟨j, c, rfl⟩⟩
theorem places_sorted {U : Setup} {t : E2E.Head} (H : PA.HeadOk U t) : (U.par t).places.Pairwise (· < ·) := by
  have ok := PA.par_ok H
  by_cases k : t.kind = .reshare
  · obtain ⟨_, a, b, _⟩ := ok.N_ok k
    exact List.pairwise_append.2 ⟨ok.S_sorted, a, fun x hx y hy => by
      have := ok.S_old x hx; have := b y hy; show x.val < y.val; omega⟩
  · rw [PA.places_old U k, List.pairwise_map]; exact H.1
/-- A process at index i of committee d on an admitted task. -/
theorem adm_of {P : SP} {d : Num} {i : Fin 128} (hp : P.p = (d.val, i)) (hi : i.val < (W d).N) (H : PA.HeadOk (setup W h) P.hd) (ok : TaskOk P.hd)
    (who : (P.hd.kind ≠ .reshare ∧ P.hd.desc = d ∧ P.hd.newDesc = d ∧ i ∈ P.hd.S ∧ P.i = oldId i) ∨
      (P.hd.kind = .reshare ∧ P.hd.desc = d ∧ i ∈ P.hd.S ∧ P.i = oldId i) ∨ (P.hd.kind = .reshare ∧ P.hd.newDesc = d ∧ P.i = newId i))
    (named : P.hd.kind ≠ .keygen → P.name.isSome ∧ P.hd.kh.isSome) (unnamed : P.hd.kind = .keygen → P.name = none ∧ P.hd.kh = none)
    (share : P.hd.kind ≠ .keygen → P.i ∈ ((setup W h).par P.hd).S → P.share.Len (2944, 1280)) : Adm W (setup W h) P := by
  have eS : ((setup W h).par P.hd).S = P.hd.W.map oldId := rfl
  have p1 : P.p.1 = d.val := by rw [hp]
  have p2 : P.p.2 = i := by rw [hp]
  have cN : (comAt W P.p.1).N = ((setup W h).com d).N := by rw [p1]; rfl
  have dN := (setup_f h d).2.1
  rcases who with ⟨k, e1, e2, m, ei⟩ | ⟨k, e1, m, ei⟩ | ⟨k, e2, ei⟩
  · refine ⟨rfl, PA.par_ok H, ?_, ok, ⟨p1 ▸ d.isLt, by rw [if_neg fun c => k c.1, ei, p2]⟩, places_sorted H, named, unnamed, fun _ kb j => ?_, share,
      fun _ => p1.trans e1.symm⟩
    · rw [PA.places_old _ k, ei]; exact mem_old.2 m
    · have kg : P.hd.kind = .keygen := by cases c : P.hd.kind <;> simp_all
      have g : (P.at (setup W h)).G = ((setup W h).par P.hd).S := if_neg k
      rw [if_neg k, g, eS, W_eq kb, H.2.2.2.1 kg, mem_old, PA.mem_parties, e1, cN, ei, p2]
      exact ⟨Iff.rfl, ⟨fun c => c ▸ rfl, PA.oldId_inj⟩⟩
  · have ne := H.2.2.2.2.2 k
    have inS : P.i ∈ ((setup W h).par P.hd).S := by rw [eS, W_eq (by rw [k]; decide), ei]; exact mem_old.2 m
    refine ⟨rfl, PA.par_ok H, List.mem_append_left _ inS, ok, ⟨p1 ▸ d.isLt, ?_⟩, places_sorted H, named, unnamed, fun c => ?_, share, fun _ => p1.trans e1.symm⟩
    · rw [if_neg fun c => ne (by rw [e1, ← p1, c.2]), ei, p2]
    · exact absurd inS (c.1.resolve_left fun x => x k)
  · have eN : ((setup W h).par P.hd).N = ((setup W h).com P.hd.newDesc).parties.map newId := if_pos k
    refine ⟨rfl, PA.par_ok H, List.mem_append_right _ ?_, ok, ⟨p1 ▸ d.isLt, ?_⟩, places_sorted H, named, unnamed, fun _ _ j => ?_, share,
      fun c => nomatch k.symm.trans c⟩
    · rw [eN, ei, mem_new, PA.mem_parties, e2, dN]; exact hi
    · rw [if_pos ⟨k, p1.trans e2.symm⟩, ei, p2]
    · have g : (P.at (setup W h)).G = ((setup W h).par P.hd).N := if_pos k
      rw [if_pos k, g, eN, mem_new, PA.mem_parties, e2, cN, ei, p2]
      exact ⟨Iff.rfl, ⟨fun c => c ▸ rfl, newId_inj⟩⟩
theorem sorted_len {l : List Nat} {n : Nat} (hs : l.Pairwise (· < ·)) (hn : ∀ i ∈ l, i < n) : l.length ≤ n := by
  have nd : l.Nodup := hs.imp fun h => Nat.ne_of_lt h
  simpa using nd.length_le_of_subset (l₂ := List.range n) fun x hx => List.mem_range.2 (hn x hx)
theorem toFin_sorted {l : List Nat} (hs : l.Pairwise (· < ·)) (hn : ∀ i ∈ l, i < 128) : (toFin l).Pairwise (· < ·) := by
  rw [← toFin_val hn, List.pairwise_map] at hs; exact hs
theorem mem_toFin {l : List Nat} (hn : ∀ i ∈ l, i < 128) {j : Fin 128} : j ∈ toFin l ↔ j.val ∈ l := by
  conv => rhs; rw [← toFin_val hn]
  exact ⟨fun c => List.mem_map.2 ⟨j, c, rfl⟩, fun c => by obtain ⟨a, ha, e⟩ := List.mem_map.1 c; exact Fin.ext e ▸ ha⟩
theorem bytes_cons {a : Nat} {b : Bytes} (ha : a < 256) (hb : IsBytes b) : IsBytes (a :: b) := fun x hx =>
  (List.mem_cons.1 hx).elim (fun e => e ▸ ha) (hb x)
theorem encTask_bytes {t : E2E.Head} (ok : TaskOk t) (nm : Option Y) : IsBytes (encTask t nm) := by
  obtain ⟨a, b, c, _, _, e, _⟩ := ok
  have k : kindByte t.kind < 256 := by cases t.kind <;> decide
  have z : IsBytes [0] := bytes_cons (by decide) nofun
  have c' : (if t.kind = .batch then t.w else 0) < 256 := by
    by_cases q : t.kind = .batch
    · rw [if_pos q] at c ⊢; exact c
    · rw [if_neg q]; decide
  refine bytes_app (bytes_app (bytes_app (bytes_app (bytes_app (bytes_app (bytes_cons k (bytes_cons a (bytes_cons b (bytes_cons c' nofun))))
    (le_bytes _ _)) (le_bytes _ _)) (bytes_cons e fun x hx => ?_)) ?_) ?_) ?_
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; have := j.isLt; omega
  · cases nm
    · exact z
    · exact bytes_cons (by decide) (Pf.bytesOf_lt _)
  · cases t.kh
    · exact z
    · exact bytes_cons (by decide) (bytes_app (le_bytes 32 _) (encQ_bytes _))
  · split
    · exact nofun
    · exact le_bytes _ _
end Threshold.JPf
