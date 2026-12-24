import Graupel.Proof.TwoWholeWideJoinQuiet
import Graupel.Proof.UpJoinRun
open Common Graupel.Proof.Commit
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Listed below joined seals streamsOf tauOf yields_streams)
export Graupel (Party)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide.Ground
export Graupel.Proof.Whole.Wide.Ground (firm_opened)
end Graupel.Proof.Two.Whole.Wide.Ground
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Ground (handle_kind sort_split)
variable {E : Engine} {S : Up.Setup E} {C : Caps} {G : Ground C S} {s : Memory S} {w : World C S} {j : Graupel.Party} {r : ℕ}
  {U : Task} {L : Listed Dig} {h : Handle (seals C E)} {c : Dig}

def Kept (G : Ground C S) (w : World C S) (s : Memory S) (x : Call C S) : Prop :=
  G.Sim w (answer G.R G.N G.T x s) fun r w' => G.Alive r.2 w' → G.Inv r.2 w'
variable (z : G.Inv s w)
include z
theorem kept_b1 {f} : G.Kept w s (.b1 j U f) := by
  rw [Kept, answer]; split_ifs with ok
  swap; · exact .pure fun _ => z
  refine (sim_coin z.stored _ _ _).map ?_
  rintro _ _ (⟨rfl, rfl⟩ | ⟨h, c, u, has, e, rfl, rfl⟩) a
  · exact z
  have none := z.ran.fresh _ le_rfl
  obtain ⟨g, b, d⟩ := grow_seal (st := G.coin U j) z (later_run (R := .sealed j U c) (r := s.next)
    (fun k B x => by simp [Memory.Holds, none] at x) (by simp [none, Run.task]) _ _) e a.2.1 fun _ _ => ⟨rfl, rfl⟩
  exact z.quiet g a b (z.ran.run g ⟨ok.2.1, ⟨ok.2.2.1, has⟩, h, u, by simp [State.sealAt]⟩ nofun (by omega)
    (by simp only [none, Run.size]; omega) (.inr (by rintro _ ⟨⟩; exact ok.2.2.2.2))) d rfl rfl rfl (fun _ _ _ => rfl)
    rfl rfl rfl rfl z.stored
omit z
theorem tau_batch {ℓ'} {x : Dig × Rounded} (m : j ∈ U.set) (e : G.seen ℓ' U (G.coin U) L j = x)
    (o : ∀ k ∈ U.set.erase j, G.seen ℓ' U (G.coin U) L k = G.look w.lots (G.coin U k) ((L k).getD 0)) :
    tauOf G.top ((G.batch w j U L).pre ++ List.ofFn x.1 ++ (G.batch w j U L).post) = G.tau ℓ' U L := by
  have part (p : Graupel.Party → Prop) [DecidablePred p] (n : ¬ p j) : Up.joined (U.set.sort.filter fun k => p k) (fun k => (if k ∈ U.set.erase j then
      G.look w.lots (G.coin U k) ((L k).getD 0) else 0).1) =
      Up.joined (U.set.sort.filter fun k => p k) fun k => (G.seen ℓ' U (G.coin U) L k).1 :=
    List.flatMap_congr fun k u => by
      have u : k ∈ U.set ∧ p k := by simpa using u
      have v := mem_erase.2 ⟨fun v : k = j => n (v ▸ u.2), u.1⟩
      beta_reduce; rw [if_pos v, o k v]
  rw [tau, batch, part (· < j) (lt_irrefl j), part (j < ·) (lt_irrefl j)]
  conv_rhs => rw [sort_split m]
  simp only [Up.joined, List.flatMap_append, List.flatMap_cons, e, List.append_assoc]
include z
theorem kept_b2 : G.Kept w s (.b2 r L) := by
  rw [Kept, answer]; split
  swap; · exact .pure fun _ => z
  next j U c R =>
  split_ifs with own
  swap; · exact .pure fun _ => z
  obtain ⟨hon, takes, h, u, e⟩ := show G.Running s w r (.sealed ..) from R ▸ z.ran.runs r
  have lt := (handle_kind u).2.2
  have room : w.made + (U.nb + 1) ≤ s.next := (Nat.add_le_add_left ((show _ = (s.run r).size by rw [R]; rfl).trans_le
    (single_le_sum (f := fun r => (s.run r).size) (fun _ _ => Nat.zero_le _) (mem_range.2 lt))) _).trans z.ran.room
  have cap := z.ran.cap
  have next : r < s.next := not_le.1 fun l => by simp [z.ran.fresh r l] at R
  refine (sim_reveal u e (by have := z.based.made; omega)).map ?_
  rintro _ w' ⟨x, n, rfl, hw⟩ a
  have new : (U, L, j) ∉ w.shown := fun m => by
    obtain ⟨h', c', y, v, o⟩ := z.sealed.shown _ _ _ m
    obtain rfl : c = c' := Option.some.inj (own.symm.trans v)
    obtain rfl := z.sealed.apart.2 h h' c (by rw [e]; rfl) (by rw [o]; rfl)
    simp [e] at o
  have old {U' L'} (b : G.Agreed w U' L') : ¬ (U' = U ∧ L' = L) := fun v => new (v.1 ▸ v.2 ▸ b.2 j (v.1 ▸ hon))
  have f : w'.lots = w.lots.openAt h (G.coin U j) (c, x) n ∧ w'.shown = (U, L, j) :: w.shown ∧ w'.sent = w.sent ∧ w'.memo = w.memo ∧
      w'.content = w.content ∧ w'.asked = w.asked ∧ w'.kept = w.kept ∧ w'.body = w.body ∧ w'.read = w.read ∧
      w'.t.stage = w.t.stage ∧ w'.t.used = w.t.used ∧ w'.t.mus = w.t.mus ∧ w'.made ≤ w.made + (U.nb + 1) ∧
      (∀ U' L', G.Agreed w U' L' → w'.base U' L' = w.base U' L') ∧ w'.disks = w.disks ∧ G.Stored w' := by
    rw [hw]; split_ifs
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, fun U' L' b => ?_, rfl, z.stored⟩
      by_cases v : U' = U
      · subst v; simp [show L' ≠ L from fun v => old b ⟨rfl, v⟩]
      · simp [v]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_add_right .., fun _ _ _ => rfl, rfl, z.stored⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := f
  have mine : w'.lots.stage h = .opened (G.coin U j) (c, x) := by simp [f1, State.openAt]
  have m := later_run (s := s) (r := r) (R := .listed j U L) (fun k B x => by simp [Memory.Holds, R] at x)
    (by simp [R, Run.task]) s.next s.toward
  have g : G.Grow (some h) s _ w w' := ⟨m, f1 ▸ keeps_open e x n, f6 ▸ List.Subset.refl _,
    f2 ▸ List.subset_cons_self .., fun _ _ _ v => ⟨f3 ▸ v, f4 ▸ rfl⟩, fun _ _ _ _ => f5 ▸ id, fun h' _ _ v d =>
      ⟨by simpa [f1, State.openAt, show h' ≠ h from fun x => d (x ▸ rfl)] using v, f7 ▸ rfl, f8 ▸ rfl⟩,
    fun _ _ _ v => by rwa [World.Has, f15]⟩
  have b : G.Sealed _ w' := ⟨f1 ▸ z.sealed.apart.openAt e x n, fun h' st y v => g.source (by
      by_cases d : h' = h
      · obtain ⟨rfl, -⟩ : G.coin U j = st ∧ (c, x) = y := by simpa [d, mine] using v
        exact ⟨r, U, R ▸ rfl, rfl, hon⟩
      · exact z.sealed.honest h' st y (by simpa [f1, State.openAt, d] using v)), fun U' L' k v => by
      rcases List.mem_cons.1 (f2 ▸ v) with v | v
      · cases v; exact ⟨h, c, x, own, mine⟩
      · obtain ⟨h', c', y, v, o⟩ := z.sealed.shown _ _ _ v; exact ⟨h', c', y, v, g.lots.opened _ _ _ o⟩⟩
  have split {U' L'} (v : G.Agreed w' U' L') : G.Agreed w U' L' ∨ (U' = U ∧ L' = L) ∧ ∀ k ∈ (U.hon G.R).erase j, (U, L, k) ∈ w.shown := by
    by_cases d : U' = U ∧ L' = L
    · obtain ⟨rfl, rfl⟩ := d
      exact .inr ⟨⟨rfl, rfl⟩, fun k o => by simpa [f2, ne_of_mem_erase o] using v.2 k (mem_of_mem_erase o)⟩
    · exact .inl ⟨v.1, fun k o => (List.mem_cons.1 (f2 ▸ v.2 k o)).resolve_left fun x => d (by cases x; exact ⟨rfl, rfl⟩)⟩
  refine z.quiet g a b (z.ran.run g ⟨hon, ⟨takes.1, takes.2.imp (g.has _ _)⟩, f2 ▸ List.mem_cons_self,
    h, c, x, u, own, mine⟩ (fun _ v => v ▸ u)
    ⟨next, le_rfl, cap⟩ (by simp only [R, Run.size]; omega) (.inl (R ▸ rfl))) ?_ f10 f11 f12 f14 f3 f4 f5 f9 f16
  split_ifs at hw with last
  swap; · exact g.based z.sealed z.based (hw ▸ rfl) (hw ▸ rfl) (hw ▸ rfl) fun _ _ v => (split v).resolve_right fun v => last v.2
  have made := z.based.made
  have below {U' L'} (v : G.Agreed w U' L') {b : ℕ} (l : b ≤ U'.nb) : w.base U' L' + b < w.made :=
    made ▸ (List.getElem?_eq_some_iff.1 (z.based.base _ _ v ⟨b, by omega⟩)).1
  have base : w'.base U L = w.made := by simp [hw]
  have blocks : w'.t.blocks = w.t.blocks ++ List.ofFn (streamsOf G.top (G.tau w'.lots U L) U.nb) := by
    rw [← tau_batch (w := w) (x := x) (mem_sdiff.1 hon).1 ((if_neg (mem_sdiff.1 hon).2).trans (by
      rw [own]; exact look_opened b.apart mine)) fun k o => ?_, hw]; · rfl
    refine (g.lots.seen fun d => ?_).trans (seen_eq (z.clean_coin (congrArg Run.task R)))
    obtain ⟨_, _, _, v, o⟩ := z.sealed.shown _ _ _ (last k (by simpa [d] using o)); rw [v]; exact firm_opened z.sealed.apart o
  refine ⟨by rw [blocks, hw]; simp [made]; omega, fun U' L' v i => ?_, fun U₁ L₁ U₂ L₂ b b' v v' l l' => ?_⟩
  · rcases split v with v | ⟨⟨rfl, rfl⟩, -⟩
    · rw [blocks, f14 _ _ v, g.lots.tau (z.sealed.firm v), List.getElem?_append_left (made ▸ below v (by omega))]
      exact z.based.base _ _ v i
    · rw [blocks, base, made, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_ofFn, dif_pos i.2]
  · rcases split v with v | ⟨⟨rfl, rfl⟩, -⟩ <;> rcases split v' with v' | ⟨⟨rfl, rfl⟩, -⟩
    · rw [f14 _ _ v, f14 _ _ v']; exact z.based.apart _ _ _ _ _ _ v v' l l'
    · rw [f14 _ _ v, base]; have := below v l; omega
    · rw [f14 _ _ v', base]; have := below v' l'; omega
    · exact fun _ => ⟨rfl, rfl⟩
theorem kept_b3 {x} : G.Kept w s (.b3 r x) := by
  rw [Kept, answer]; split
  swap; · exact .pure fun _ => z
  next j U L R =>
  refine (sim_tested z _ _ _ _).bind ?_
  rintro (_ | y) w ⟨z, t⟩
  · exact .pure fun _ => z
  refine (Sim.reads fun _ _ a => a _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (Sim.reads fun _ _ a => yields_streams a _ _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .pure ?_
  split_ifs with ok <;> intro a
  swap; · exact z
  have next : r < s.next := not_le.1 fun l => by simp [z.ran.fresh r l] at R
  have m (B : _ × _) := later_run (s := s) (r := r) (R := .held j U L B.1 B.2) (fun k B x => by simp [Memory.Holds, R] at x)
    (by simp [R, Run.task]) s.next s.toward
  refine z.memory (m (_, _)) a (z.ran.run (.self (m (_, _))) ⟨show G.Running s _ r (.listed j U L) from R ▸ z.ran.runs r,
    fun k o => (t _ rfl k (mem_sdiff.1 o).1).1, ?_, ok, fun k b e => by
      beta_reduce at e; split_ifs at e with h; exact ⟨h, (Option.some.inj e).symm⟩⟩
    nofun ⟨next, le_rfl, z.ran.cap⟩ (by simp only [R, Run.size]; omega) (.inl (R ▸ rfl)))
  exact congrArg (fun l => tauOf G.top (_ ++ l)) (List.flatMap_congr fun k o => by
    beta_reduce; rw [(t _ rfl k ((mem_sort _).1 o)).2, seen_eq (z.clean_coin (congrArg Run.task R))])
theorem kept_bind {n I} : G.Kept w s (.bind r n I) := by
  rw [Kept, answer]
  refine .pure ?_
  split
  swap; · exact fun _ => z
  next j U L tau v R =>
  split_ifs with ok <;> intro a
  swap; · exact z
  have next : r < s.next := not_le.1 fun l => by simp [z.ran.fresh r l] at R
  have m (B : Fixed S) (e : B.task = U) := later_run (s := s) (r := r) (R := .fixed j B)
    (fun k B x => by simp [Memory.Holds, R] at x) (by simp [R, Run.task, e]) s.next s.toward
  obtain ⟨co, ev⟩ := show G.Running s w r (.held ..) from R ▸ z.ran.runs r
  refine z.memory (m _ rfl) a (z.ran.run (.self (m _ rfl)) ⟨co, ev.1, ev.2.1, ev.2.2.1, fun k b e => ev.2.2.2 k b ?_⟩ nofun
    ⟨next, le_rfl, z.ran.cap⟩ (by simp only [R, Run.size]; omega) (.inl (R ▸ rfl)))
  dsimp only at e; split_ifs at e; exact e
end Graupel.Proof.Two.Whole.Wide.Ground
