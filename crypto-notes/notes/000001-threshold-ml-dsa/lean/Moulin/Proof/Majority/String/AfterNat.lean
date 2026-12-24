import Moulin.Proof.Majority.String.AfterLift
import MoulinUnaided.Proof.Whole.Channels.AfterNat
open MoulinUnaided.Box MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap Bound Opens sigma)
open Moulin.Proof.Box (Ora X)
open MoulinUnaided.Whole.CheckLayer (Reading valued up upMember upWave ups_inj Agrees Reply Low Log net look ran held retag waived Notes padded takes up_up up_zero ups_ups ups_ups' ups_zero field_up due_up Whole sets sets_of sets_ran map_congr Lay held_up go_zero put_self serve_call)
variable {G : Setup} {α γ δ Q : Type} (β : ℕ → Reading G) {r : ℕ} {j : Party G}
attribute [local irreducible] Bits.list Value.list

def liftP (z : PadLayer.State G) : PadLayer.State G :=
  ⟨(lift β z.w.1, z.w.2), fun d => z.pads (d.1, d.2.1, d.2.2.map (up (-β d.2.1))), z.bare⟩
theorem stepped_lift (z : PadLayer.State G) {x x' : Call G} (hx : ∀ (l : List (Request G)), moved x' (l.map fun a => upWave (β a.run) a) =
    (moved x l).map fun a => upWave (β a.run) a) (m s) : (liftP β z).stepped x' (m, lift β s, z.w.2) =
      Prod.map id (liftP β) <$> z.stepped x (m, s, z.w.2) := by
  have e : trip x' m (lift β s) = (trip x m s).map fun y => ((y.1.1, y.1.2.1, y.1.2.2.map (up (β y.1.2.1))), y.2) := by
    simp only [trip, show (lift β s).requests = s.requests.map (fun a => upWave (β a.run) a) from rfl, hx, show (lift β s).runs = s.runs from rfl]
    cases moved x s.requests with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, due_up, Option.map_bind, Function.comp_def]
      exact congrArg _ (funext fun u => congrArg _ (funext fun m => congrArg _ (funext fun y =>
        congrArg (fun l => some (_, _, vec l)) (field_up _ _ _))))
  unfold State.stepped
  rw [e]
  cases trip x m s with
  | none => rfl
  | some y =>
    simp only [Option.map_some, Option.elim_some, Functor.map_map, State.sentOn, liftP, ups_ups, Prod.map, id]
    refine congrArg (· <$> _) (funext fun π => congrArg (fun p => (_, PadLayer.State.mk _ p _)) (funext fun d => ?_))
    by_cases c : d = (y.1.1, y.1.2.1, y.1.2.2.map (up (β y.1.2.1)))
    · subst c; simp only [update_self, ups_ups]
    · rw [update_of_ne c, update_of_ne fun e => c (by rw [← e, ups_ups'])]
theorem net_lift (z : PadLayer.State G) (y : Item G) (hy : ∀ u ∈ z.w.1.runs[r]?, CheckLayer.Agrees (β r) (s := z.w.1) r j u y) :
    PadLayer.answer (net r j (up (β r) y)) (liftP β z) = Prod.map id (liftP β) <$> PadLayer.answer (net r j y) z := by
  refine (bind_map_left (fun o : Option Msg × Box.State G => (o.1, o.2, z.w.2)) _ ((liftP β z).stepped (.net r j (up (β r) y)))).trans
    (Eq.trans ?_ (congrArg _ (bind_map_left (fun o : Option Msg × Box.State G => (o.1, o.2, z.w.2)) _ (z.stepped (.net r j y)))).symm)
  rw [show Box.answer (.net r j (up (β r) y)) (liftP β z).w.1 = _ from inRun_lift β fun u hu => step_lift β y (hy u hu),
    bind_map_left, _root_.map_bind]
  exact bind_congr fun o => stepped_lift β z (fun l => by cases y <;> first | rfl | exact List.getLast?_map) _ _
theorem whole_lift (x : Ask G) (hx : Whole x) (z : PadLayer.State G) :
    PadLayer.answer x (liftP β z) = (fun o => (o.1, liftP β o.2)) <$> PadLayer.answer x z := by
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · cases x with
    | ora y => rfl
    | unpad c => rfl
    | turn c y =>
      refine (bind_map_left (fun o : Option Msg × Box.State G => (o.1, o.2, z.w.2)) _ ((liftP β z).stepped (.turn c y))).trans
        (Eq.trans ?_ (congrArg _ (bind_map_left (fun o : Option Msg × Box.State G => (o.1, o.2, z.w.2)) _ (z.stepped (.turn c y)))).symm)
      rw [show Box.answer (.turn c y) (liftP β z).w.1 = _ from inWave_lift β fun u a => turn_lift β c a y, bind_map_left,
        _root_.map_bind]
      exact bind_congr fun o => stepped_lift β z (fun l => List.getElem?_map) _ _
    | toss | keygen | batch | reshare => exact h.elim
    | _ => exact hx.elim
  · by_cases c : z.w.2.length < G.coins <;> simp only [PadLayer.answer, Join.answer, liftP, c, if_true, if_false] <;> rfl
  · have e (s : Box.State G) : (Join.translate (.gate rid a u out)).serve Box.answer (lift β s) =
        (fun o => (o.1, lift β o.2)) <$> (Join.translate (.gate rid a u out)).serve Box.answer s := by
      simp only [Join.translate]
      split <;> (try split_ifs) <;> first | rfl | (rw [CheckLayer.serve_call, CheckLayer.serve_call]; exact gate_lift β _ id s)
    simp only [PadLayer.answer, Join.answer, bind_map_left, _root_.map_bind]
    rw [show synced (liftP β z).w = lift β (synced z.w) from rfl, e, bind_map_left]
    exact bind_congr fun | (none, _) => rfl | (some _, _) => rfl
theorem relay_lift (z : PadLayer.State G) (L : Seen G) : PadLayer.answer (.up ⟨.relay r j (L.map (up (β r))), trivial⟩) (liftP β z) =
    (fun o => (o.1, liftP β o.2)) <$> PadLayer.answer (.up ⟨.relay r j L, trivial⟩) z := by
  show _ <$> _ <$> Box.answer (.relay r j (L.map (up (β r)))) (lift β z.w.1) = _ <$> _ <$> _ <$> Box.answer (.relay r j L) z.w.1
  rw [show Box.answer (.relay r j (L.map (up (β r)))) (lift β z.w.1) = _ from inRun_lift β fun u _ => follow_lift β L]
  simp only [Functor.map_map]; rfl
def upLog (log : Log G) : Log G := log.map fun x => (x.1, x.2.1, x.2.2.1.map (up (β x.2.1)), x.2.2.2)
def lifted (z : Log G × Notes G × PadLayer.State G) : Log G × Notes G × PadLayer.State G :=
  (upLog β z.1, (sets z.2.2, z.2.1.2), liftP β z.2.2)
theorem mem_upLog {log : Log G} {i L x} : (i, r, L.map (up (β r)), x) ∈ upLog β log ↔ (i, r, L, x) ∈ log :=
  List.mem_map_of_injective (a := (i, r, L, x)) fun a b e => by
    obtain ⟨a1, a2, a3, a4⟩ := a
    obtain ⟨b1, b2, b3, b4⟩ := b
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e, rfl⟩ := e
    rw [ups_inj _ e]
variable {K : ℕ → ComKeys (eng G)} {n : Notes G} {z : PadLayer.State G} {log : Log G}
variable (K) in
def reads (z : Notes G × PadLayer.State G) (p : Lay G γ) : X (γ × Log G × Notes G × PadLayer.State G) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> p.serve (commits K false CheckLayer.padded) ((sets z.2, z.1.2), liftP β z.2)
variable (K) in
def tests (z : Notes G × PadLayer.State G) (p : Lay G γ) : X (γ × Log G × Notes G × PadLayer.State G) :=
  (fun o => (o.1.1, lifted β (o.1.2, o.2))) <$> p.serve (commits K true CheckLayer.padded) z
theorem lay_if {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} (e : c' ↔ c) {a a' b b' : Lay G γ} {z}
    (h1 : c → reads β K z a' = tests β K z a) (h2 : reads β K z b' = tests β K z b) :
    reads β K z (if c' then a' else b') = tests β K z (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h, if_pos (e.2 h), h1 h]
  · rw [if_neg h, if_neg (mt e.1 h), h2]
theorem lay_pass {x x' : Ask G} (f : PadLayer.Reply x → PadLayer.Reply x') {k : PadLayer.Reply x → Lay G γ} {k' : PadLayer.Reply x' → Lay G γ}
    (hx : PadLayer.answer x' (liftP β z) = (fun o => (f o.1, liftP β o.2)) <$> PadLayer.answer x z) (hr : ∀ m l, ran x' (f m) l = ran x m l)
    (hk : ∀ m z, reads β K z (k' (f m)) = tests β K z (k m)) :
    reads β K (n, z) (.ask (.pass x') k') = tests β K (n, z) (.ask (.pass x) k) := by
  show _ <$> ((_ <$> PadLayer.answer x' (liftP β z)) >>= _) = _ <$> ((_ <$> PadLayer.answer x z) >>= _)
  rw [hx, Functor.map_map, CheckLayer.map_congr (sets_ran x z) (f' := fun o => (f o.1, (sets o.2, n.2), liftP β o.2))
    fun o h => by simp only [h, hr, Bool.false_eq_true, if_false], bind_map_left, bind_map_left, _root_.map_bind, _root_.map_bind]
  exact bind_congr fun o => hk o.1 (n, o.2)
theorem lay_commit {k k' : Value → Lay G γ} (hk : ∀ m z, reads β K z (k' m) = tests β K z (k m)) (z) :
    reads β K z (.ask (.commit r j) k') = tests β K z (.ask (.commit r j) k) := by
  show _ <$> (commits K false CheckLayer.padded (.commit r j) _ >>= _) = _ <$> (commits K true CheckLayer.padded (.commit r j) _ >>= _)
  simp only [commits, show (CheckLayer.padded.get (liftP β z.2)).place r j = upMember (β r) ((CheckLayer.padded.get z.2).place r j) from rfl, held_up]
  exact congrArg (Prog.draw _) (funext fun ν => congrArg (Prog.draw _) (funext fun b =>
    let σ := held ((CheckLayer.padded.get z.2).place r j).stage + ν
    hk (com (K r j) (sigma (Moulin.coords σ)) b) ((z.1.1, update z.1.2 r (update (z.1.2 r) j (σ, b))), z.2)))
theorem retag_lift (s : Box.State G) (σ) : retag (lift β s) σ = lift β (retag s σ) := by
  obtain ⟨_, _, _, tags, _⟩ := s; cases tags <;> rfl
theorem lift_waived (s : Box.State G) {c L} (e : (s.place r j).seen = .coms c :: L) (l) : lift β (waived s r j l) = lift β s := by
  unfold waived
  split
  · next L' y c' k h =>
    rw [h] at e; cases e
    rw [lift_put, show upMember (β r) ⟨_, .opens y l k⟩ = (lift β s).place r j from (congrArg (upMember (β r)) h).symm, put_self]
  · rfl
def Binds (K : ℕ → ComKeys (eng G)) (z : PadLayer.State G) : Prop := ∀ r, ∀ u ∈ z.w.1.runs[r]?, ∀ i ∈ u.parties ∩ G.C, ∀ c x o,
  Opens (K r i) c (sigma (Moulin.coords x)) o → β r i c = x
variable {β} (hK : Binds β K z)
include hK
theorem takes_lift (y : Item G) : let L := (z.w.1.place r j).seen
    let P := z.w.1.runs[r]?.elim ∅ (·.parties)
    reads β K (n, z) (takes (β r) (K r) r j y (L.map (up (β r))) P (upLog β log)) = tests β K (n, z) (takes 0 (K r) r j y L P log) := by
  intro L P
  have go (z : PadLayer.State G) (hy : ∀ u ∈ z.w.1.runs[r]?, CheckLayer.Agrees (β r) (s := z.w.1) r j u y) {k k' : _ → Lay G (CheckLayer.Reply (net r j y))} :=
    lay_pass β (K := K) (n := n) (x := net r j y) (x' := net r j (up (β r) y)) id (k := k) (k' := k') (net_lift β z y hy) fun _ _ => rfl
  have sent (l : Listing G) : (∀ i ∈ P \ G.C, (i, r, L.map (up (β r)), l.aux i) ∈ upLog β log) ↔
    ∀ i ∈ P \ G.C, (i, r, L, l.aux i) ∈ log := forall₂_congr fun _ _ => mem_upLog β
  cases y with
  | sums | opened =>
    refine go z (fun _ _ => nofun) fun m z => lay_if β .rfl (fun _ => ?_) rfl
    exact lay_commit β (fun _ _ => rfl) z
  | coms l =>
    refine lay_if β (sent l) (fun _ => ?_) rfl
    simp only [up_zero]
    refine (go z (fun _ _ => nofun) fun ⟨m, p⟩ z => ?_).trans (congrArg (tests β K (n, z)) (go_zero _ _).symm)
    rcases m with _ | m
    · rfl
    cases m
    case opening σ =>
      let o := z.1.2 r j
      exact congrArg (fun t => (Prog.ret (((some (Msg.opening o.1), p), o.2.list), (j, r, up (β r) (.coms l) :: L.map (up (β r)), o.2.list) ::
        upLog β log, (sets z.2, z.1.2), { liftP β z.2 with w := (t, z.2.w.2) }) : X _)) (retag_lift β z.2.w.1 o.1)
    all_goals rfl
  | opens l yq =>
    refine lay_if β (and_congr (sent l) (exists_congr fun c => ⟨fun ⟨L', hL, h⟩ => ⟨L'.map (up (-β r)), ?_, h⟩, fun ⟨L', hL, h⟩ =>
      ⟨_, by rw [hL, up_zero]; rfl, h⟩⟩)) (fun ⟨c1, c, L', hL, c0, c2⟩ => ?_) rfl
    swap
    · rw [up_zero, ← ups_ups (β r) L, hL, List.map_cons, up_up]
    · rw [up_zero] at hL
      let z' : PadLayer.State G := CheckLayer.padded.put z (waived z.w.1 r j l)
      have e1 : liftP β z' = liftP β z := congrArg (fun t => PadLayer.State.mk (t, _) _ _) (lift_waived β _ hL l)
      have e2 : z'.w.1.runs = z.w.1.runs := by show (waived ..).runs = _; unfold waived; split <;> rfl
      have e3 : z'.w.1.place r j = ⟨L, match (z.w.1.place r j).stage with | .opens y _ k => .opens y l k | x => x⟩ := by
        show (waived ..).place r j = _
        unfold waived
        split
        · next h => simp only [L, h, State.put, update_self]
        · next h => rcases e : z.w.1.place r j with ⟨L₀, st⟩; cases st <;> first | exact (h _ _ _ _ e).elim | simp only [L, e]
      have := go z' (k := fun m => .ret ((m, []), log)) (k' := fun m => .ret ((m, []), upLog β log)) (fun u hu l' yq' e => by
        cases e
        refine ⟨c, L', e3 ▸ hL, fun i hi => ?_, fun y c k e => ?_⟩
        · have m := mem_inter.1 hi
          have := hK r u (e2 ▸ hu) i hi _ _ _ (c2 i (by simp only [P, ← e2, Option.mem_def.1 hu]; exact m.1))
          simp only [valued, c0, Pi.zero_apply, zero_add, this]
        · rw [e3] at e
          cases h : (z.w.1.place r j).stage <;> rw [h] at e <;> cases e
          rfl) fun _ _ => rfl
      simp only [reads, e1, sets_of e2] at this
      exact this
  | _ => exact go z (fun _ _ => nofun) fun _ _ => rfl
theorem host_lift (x : Ask G) : host β K false CheckLayer.padded x (lifted β (log, n, z)) =
    (fun o => (o.1, lifted β o.2)) <$> host 0 K true CheckLayer.padded x (log, n, z) := by
  refine Eq.trans (b := tests β K (n, z) (layer 0 K x log)) ?_ (by rw [host, Functor.map_map]; rfl)
  show reads _ K (n, z) (layer _ K x (upLog _ log)) = _
  have same (x : Ask G) (hx : Whole x) := lay_pass β (K := K) (n := n) (x := x) id
    (k := fun m => .ret ((m, ([] : List ℕ)), log)) (k' := fun m => .ret ((m, []), upLog _ log)) (whole_lift _ x hx z)
    (fun _ _ => rfl) fun _ _ => rfl
  rcases x with ⟨x, h⟩ | _ | _
  · cases x with
    | net r j y =>
      refine lay_if _ .rfl (fun _ => rfl) ?_
      refine Eq.trans ?_ (takes_lift (n := n) (z := z) (log := log) hK y)
      have : (sets z).getD r ∅ = z.w.1.runs[r]?.elim ∅ (·.parties) := by
        rw [sets, List.getD_eq_getElem?_getD, List.getElem?_map]; cases z.w.1.runs[r]? <;> rfl
      rw [← this]; rfl
    | relay r j L =>
      refine (lay_pass _ (x := .up ⟨.relay r j L, h⟩) (x' := .up ⟨.relay r j (L.map (up (β r))), h⟩) id
        (k := fun m => .ret ((m, []), log)) (relay_lift _ z L) (fun _ _ => rfl) fun _ _ => rfl).trans ?_
      show _ = tests _ K _ (.ask (Low.pass (.up ⟨.relay r j (L.map (up 0)), h⟩)) fun m : Option Msg × _ => .ret ((m, []), log))
      have := ups_zero L
      generalize L.map (up 0) = L' at this
      subst this; rfl
    | look =>
      have z0 : up (-0 : Reading G) = id := funext fun y => by rw [neg_zero, up_zero]; rfl
      have z1 : upTag (-0 : ℕ → Reading G) = id := funext fun y => by simp only [upTag, CheckLayer.upTag, Pi.neg_apply, Pi.zero_apply, z0, List.map_id, id]
      refine congrArg (fun v => Prog.ret (((v, none), []), _)) ?_
      simp only [State.look, liftP, lift, upMember, upWave, List.map_map, Function.comp_def, upTag, CheckLayer.upTag, Pi.neg_apply, Pi.zero_apply, up_up, z0, z1, List.map_id',
        List.map_id]
    | toss | keygen | batch | reshare => exact h.elim
    | _ => exact same _ trivial
  all_goals exact same _ trivial
end MoulinUnaided.Whole.CheckKeys
