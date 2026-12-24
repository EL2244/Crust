import MoulinUnaided.Proof.Whole.Channels.LateDigCoded
import MoulinUnaided.Proof.Whole.Channels.LateDigUnwind
import MoulinUnaided.Whole.Digest.Codes
open Common.Hop Shared.Gauss Moulin.Proof
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.OnHosts
open Classical Finset MoulinUnaided.Whole.Pairwise Common Moulin.Proof.Link
open Common (Game)
variable {G : Moulin.Engine.Setup} {It Pad Share Long P ι α : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long]
  [Nonempty Long] (A : P → Codes G It Pad Share Long)

def code (y : P × In G It Pad Share Long) : Bytes := (A y.1).code y.2
def tagged (p : Prog (ι × P × In G It Pad Share Long) (fun y => y.2.2.Val) α) :
    Prog ((ι × Label) × P × In G It Pad Share Long) (fun c => W (Pad := Pad) (Share := Share) (Long := Long) c.1) α :=
  p.via fun y : ι × P × In G It Pad Share Long => cast (read_eq _ []) <$>
    call (R := fun c : (ι × Label) × P × In G It Pad Share Long => W c.1) ((y.1, y.2.2.label), y.2)
theorem lazy_tagged (p : Prog (ι × P × In G It Pad Share Long) (fun y => y.2.2.Val) α) :
    onTable ν (tagged p) = lazy (V := fun y : ι × P × In G It Pad Share Long => y.2.2.Val) (fun _ => unif _) p fun _ => none :=
  tools.tables.1 _ _ _ _ (fun c : (ι × Label) × P × In G It Pad Share Long => W c.1) _ (fun c => ν c.1)
    (fun y : ι × P × In G It Pad Share Long => ((y.1, y.2.2.label), y.2)) (fun _ => cast (read_eq _ [])) p
    (fun a b e => Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj e).2) fun _ => unif_cast _
theorem real_eq (f) (D : Caller fun y : ι × P × In G It Pad Share Long => y.2.2.Val) :
    (keying ι (fun k (y : P × In G It Pad Share Long) => (A y.1).through f k y.2) true).chance D =
      (keying ι f true).chance (coded A D) := by
  simp only [keying, Hop.box, chance_on, play, pure_bind, coded]
  refine congrArg (fun p => (lazy _ p _ true).toReal) ?_
  generalize D () = p
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask _) (funext fun _ => ih _)
theorem serve_noted (p : Prog (ι × P × In G It Pad Share Long) (fun y => y.2.2.Val) α)
    (m : List ((ι × Label) × P × In G It Pad Share Long)) :
    (p.serve (fun y l => (·, y.2 :: l) <$> ask A y) (m.map (·.2))).via
      (fun y : ι × Label × Bytes => call (R := fun c : (ι × Label) × Bytes => W c.1) ((y.1, y.2.1), y.2.2)) =
    (fun r => (r.1, r.2.map (·.2))) <$> (tagged p).serve
      (fun c l => .ask (c.1, code A c.2) fun y => .ret (y, c :: l)) m := by
  induction p generalizing m with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b m)
  | ask y k ih => exact congrArg (Prog.ask _) (funext fun v => ih _ (((y.1, y.2.2.label), y.2) :: m))
def relabel (c : (ι × Label) × P × In G It Pad Share Long) : (ι × Label) × P × In G It Pad Share Long := ((c.1.1, c.2.2.label), c.2)
theorem noted_relabel (p : Prog (ι × P × In G It Pad Share Long) (fun y => y.2.2.Val) α)
    (m : List ((ι × Label) × P × In G It Pad Share Long)) (hm : m.map relabel = m) :
    (tagged p).serve (R' := fun c : (ι × Label) × Bytes => W c.1) (fun c l => .ask (c.1, code A c.2) fun y => .ret (y, c :: l)) m =
      (fun r => (r.1, r.2.map relabel)) <$> (tagged p).serve (fun c l => .ask (c.1, code A c.2) fun y => .ret (y, c :: l)) m := by
  induction p generalizing m with
  | ret a => exact congrArg (fun l => Prog.ret (a, l)) hm.symm
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b m hm)
  | ask y k ih => exact congrArg (Prog.ask _) (funext fun v => ih _ (((y.1, y.2.2.label), y.2) :: m) (congrArg (_ :: ·) hm))
theorem clash (hA : ∀ p, (A p).Ok) {l : List (P × In G It Pad Share Long)} {a b : P × In G It Pad Share Long} (ha : a ∈ l) (hb : b ∈ l)
    (hl : a.2.label = b.2.label) (hne : a ≠ b) (he : code A a = code A b)
    (hu : ¬ ((∃ y ∈ l, ∃ z ∈ l, y.1 ≠ z.1) ∨ ∃ y ∈ l, (A y.1).Reused (l.map (·.2)))) :
    ∃ y ∈ l.head?, (A y.1).Collides ((A y.1).found (l.flatMap fun z => ((A y.1).hashes z.2).2)) := by
  obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ha)
  have one (z) (hz : z ∈ y :: l') : z.1 = y.1 := by_contra fun h => hu (.inl ⟨z, hz, y, List.mem_cons_self, h⟩)
  refine ⟨y, rfl, by_contra fun hn => hne (Prod.ext ((one a ha).trans (one b hb).symm) ?_)⟩
  refine code_inj (hA y.1) (apart_of (hA y.1) hn) (fun _ h => List.mem_flatMap.2 ⟨a, ha, h⟩) (fun _ h => List.mem_flatMap.2 ⟨b, hb, h⟩)
    (fun h => hu (.inr ⟨y, List.mem_cons_self, h⟩)) (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) hl ?_
  rwa [code, code, one a ha, one b hb] at he
theorem priced : Coded := fun G It Pad Share Long P ι _ _ _ _ _ _ A f D hA => by
  have h := Link.renamed ν (fun _ => code A) (tagged (D ()))
  have e1 : (keying ι f false).chance (coded A D) = (onTable ν (Link.coded (fun _ => code A) (tagged (D ()))) true).toReal := by
    rw [table_eq, ← lazy_bytes, coded, Link.coded, tagged, via_via, via_via]; rfl
  have e2 : (keying ι (fun k (y : P × In G It Pad Share Long) => (A y.1).through f k y.2) false).chance D =
      (onTable ν (tagged (D ())) true).toReal := by rw [table_eq, lazy_tagged]
  let Q := onTable ν (Link.noted (fun _ => code A) (tagged (D ())))
  have list (E : List (P × In G It Pad Share Long) → Bool) : odds (E <$> asked A D) =
      (avg Q fun r => indB (E (r.2.map (·.2)))).toReal := by
    rw [odds, fixed_map, asked, fixed_aside, raise_lower, lazy_map, ← lazy_bytes,
      show ([] : List (P × In G It Pad Share Long)) = ([] : List ((ι × Label) × P × In G It Pad Share Long)).map (·.2) from rfl,
      serve_noted, onTable, lazy_map, PMF.map_comp, PMF.map_comp, map_true]
    rfl
  have fin (E : Bool × List ((ι × Label) × P × In G It Pad Share Long) → Bool) : avg Q (fun r => indB (E r)) ≠ ⊤ :=
    map_true Q E ▸ PMF.apply_ne_top _ _
  have e3 : (Q.map (fun r => decide (Clash (fun _ => code A) r.2)) true).toReal ≤ coll A D + reuse A D := by
    rw [coll, reuse, list, list, ← ENNReal.toReal_add (fin _) (fin _), map_true]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, fin _⟩) ?_
    rw [← Tool.Hyb.avg_add]
    have q : Q = Q.map fun r => (r.1, r.2.map relabel) := by
      simp only [Q, Link.noted, onTable]
      rw [← lazy_map, ← noted_relabel A _ [] rfl]
    rw [q, Tool.Hyb.avg_map, Tool.Hyb.avg_map]
    refine Tool.Hyb.avg_mono _ fun r => ?_
    by_cases hc : Clash (fun _ => code A) (r.2.map relabel)
    · obtain ⟨a', h1, b', h2, hl, hne, he⟩ := hc
      generalize hm : (r.2.map relabel).map (·.2) = m
      have m1 : a'.2 ∈ m := hm ▸ List.mem_map_of_mem h1
      have m2 : b'.2 ∈ m := hm ▸ List.mem_map_of_mem h2
      by_cases hu : (∃ y ∈ m, ∃ z ∈ m, y.1 ≠ z.1) ∨ ∃ y ∈ m, (A y.1).Reused (m.map (·.2))
      · rw [decide_eq_true hu]; exact (Tool.Hyb.ind_le _).trans le_add_self
      have := clash A hA m1 m2 (by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 h1
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 h2
        exact (Prod.mk.inj hl).2) hne he hu
      rw [decide_eq_true this]; exact (Tool.Hyb.ind_le _).trans le_self_add
    · simp [indB, hc]
  rw [prf, prf, real_eq, e1, e2, add_assoc]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (h.trans e3))
end MoulinUnaided.Whole.DigestLayer.OnHosts
