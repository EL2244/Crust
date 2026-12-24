import MoulinMajority.Proof.FlowMove
import MoulinMajority.Proof.LinkKeepCall
open Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.Linking.Keep.Act
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {k : Kit G} {g : Fix'} {s s' : Wires G} {σ σ' σ'' : Mach G} {l : Link G}

theorem runs_and {P P' : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply β} (h : Runs k g P p σ) (h' : Runs k g P' p σ) :
    Runs k g (fun b σ => P b σ ∧ P' b σ) p σ := by
  induction p generalizing σ with
  | ret b => exact ⟨h, h'⟩
  | draw q f ih => exact fun b => ih b (h b) (h' b)
  | ask x f ih => exact ⟨h.1, fun y σ' d e => ih y (h.2 y σ' d e) (h'.2 y σ' d e)⟩
theorem ok_and {p : W G β} {Q Q' : β → Wires G → Mach G → Prop} (h : Ok k g p s σ Q) (h' : Ok k g p s σ Q') :
    Ok k g p s σ fun b s σ => Q b s σ ∧ Q' b s σ := fun e => (runs_and (h e) (h' e)).mono fun y _ r =>
  ⟨r.1.1, by rcases y with ⟨_ | b, s⟩; exacts [r.1.2, ⟨r.1.2, r.2.2⟩]⟩

theorem moves_pure {x : Move G} {z z' : GameState G} {y : x.Reply} {y₀ w₀} (e : (StepCall.move x).answer z = .ret (y₀, w₀, z.2))
    (h : Moves g (.move x) z y z') : y = y₀ ∧ z' = (w₀, z.2) := by
  unfold Moves at h; rw [e] at h; exact Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h)
theorem moves_start {j t} {z z' : GameState G} {y : Response G} (h : Moves g (.move (.start j t)) z y z') :
    y = .quiet ∧ z' = z ∨ y = .sent {} ∧ z' = (z.1.begun Task.plan j t, z.2) ∧ t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt := by
  by_cases c : z.1.Starts j t (z.2.share t j).isSome
  · exact .inr ((moves_pure (by simp only [StepCall.answer, host, answer_start]; exact congrArg (fun r : Response G × World G =>
      (Prog.ret (r.1, r.2, z.2) : X _)) (if_pos c)) h).elim fun a b => ⟨a, b, c.1, c.2.1⟩)
  · exact .inl (moves_pure (by simp only [StepCall.answer, host, answer_start]; exact congrArg (fun r : Response G × World G =>
      (Prog.ret (r.1, r.2, z.2) : X _)) (if_neg c)) h)
theorem moves_stop {e a} {z z' : GameState G} {y : Response G} (ha : z.1.runs[e]? = some a) (h : Moves g (.move (.abort e)) z y z') :
    z' = ({ z.1 with runs := z.1.runs.set e { a with wait := none } }, z.2) ∧ (a.transcript.past = [] → y = .quiet) := by
  obtain ⟨v, u⟩ := moves_pure (by simp only [StepCall.answer, host, answer_stop, ha]; rfl) h
  exact ⟨u, fun n => v.trans (if_neg fun c => c.2.2.1 n)⟩
theorem moves_wave {e ts msg b} {z z' : GameState G} (h : Moves g (.move (.online (.sign e ts msg))) z (.sent b) z') : ts.Pairwise (· < ·) := by
  by_contra n
  have : (StepCall.move (.online (.sign e ts msg))).answer z = .ret (.quiet, z.1, z.2) := by
    simp only [StepCall.answer, host, answer_after, mode]
    rcases hz : z.2.runs[e]? with _ | a
    · simp only [StateT.run, Functor.map, StateT.map, State.answer, hz]; rfl
    · rcases hk : a.result with _ | _ | p <;> simp only [StateT.run, Functor.map, StateT.map, State.answer, hz, hk, n, false_and, and_false, if_false] <;> rfl
  cases (moves_pure this h).1

theorem hashed_len (F : Firm k g s σ) {w p y} (h : Hashed σ w p y) : y.length = 64 := by simpa using congrArg List.length (F.hashes _ h)
theorem chain_len {t p nb rid y n tr st past} (c : Chain g s σ t p nb rid y n tr st past) :
    past.length = (if tr = 0 then n else n + 1) ∧ (tr = 0 → st = 0) ∧ ∃ w q, Hashed σ w q y := by
  induction c with
  | base _ a => exact ⟨rfl, fun _ => rfl, _, _, a⟩
  | pass _ hk _ ih => exact ⟨after_length hk ih.1, fun _ => rfl, ih.2.2⟩
  | view _ _ _ _ _ _ _ _ a _ _ ih => exact ⟨by rw [List.length_cons, ih.1]; split_ifs <;> rfl, ih.2.1, _, _, a⟩
  | wave ts _ _ _ _ b _ a _ ih =>
    have := mt List.length_eq_zero_iff.1 b
    exact ⟨by rw [List.length_cons, ih.1, if_pos rfl, if_neg this], fun e => (this e).elim, _, _, a⟩

theorem grows_wire (σ : Mach G) (rosters : s.committees ⊆ s'.committees) (barred : s.barred ⊆ s'.barred) (recs : s'.stored = s.stored)
    (o : ∀ x, x ∈ origins s' ↔ x ∈ origins s) (r : ∀ e, Replied s e → Replied s' e) : Grows s σ s' σ :=
  { Grows.refl s σ with
    rosters := rosters, barred := barred, recs := recs ▸ fun _ m => m, origins := fun x m => (o x).2 m
    fresh := fun x m => .inl ((o x).1 m), replied := fun e _ => r e }
theorem rides_same (i : Inv k g s σ) (h : Grows s σ s' σ) {l} (m : l ∈ s.links) : Rides g s' σ l :=
  (i.2 l m).mono i.1 h (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ => rfl
theorem inv_close (i : Inv k g s σ) {c} (e : s.links[c]? = some l) : let s' := { s with links := s.links.set c { l with isOpen := false } }
    Inv k g s' σ ∧ Grows s σ s' σ ∧ ∀ l' ∈ s'.links, l'.isOpen → l'.runBelow ≠ l.runBelow := by
  intro s'
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have o : origins s' = origins s := by
    simp only [origins, s', List.map_set]
    exact List.ext_getElem? fun n => by
      rw [List.getElem?_set]; split_ifs with u v
      · rw [← u, List.getElem?_map, e]; rfl
      · simp only [List.length_map] at v; omega
      · rfl
  have get {n l'} (u : s'.links[n]? = some l') : n = c ∧ l' = { l with isOpen := false } ∨ n ≠ c ∧ s.links[n]? = some l' := by
    simp only [s', List.getElem?_set] at u; split_ifs at u with v
    exacts [.inl ⟨v.symm, (Option.some.inj u).symm⟩, .inr ⟨Ne.symm v, u⟩]
  have h : Grows s σ s' σ := grows_wire σ (fun _ m => m) (fun _ m => m) rfl (fun _ => by rw [o]) fun e' r l' m a b => by
    obtain ⟨n, u⟩ := List.getElem?_of_mem m
    rcases get u with ⟨-, rfl⟩ | ⟨-, u⟩
    exacts [rfl, r l' (List.mem_of_getElem? u) a b]
  refine ⟨⟨i.1.grow h i.1.calm (made := fun _ m => .inl (o ▸ m)) (places := .inr fun n n' a b u v w => ?_)
    (brief := .inr (i.1.brief_set (i.1.brief l (List.mem_of_getElem? e)))), fun l' m => ?_⟩, h, fun l' m op w => ?_⟩
  · rcases get u with ⟨rfl, rfl⟩ | ⟨-, u'⟩ <;> rcases get v with ⟨e', rfl⟩ | ⟨-, v'⟩
    exacts [e'.symm, i.1.places _ _ _ _ e v' w, e' ▸ i.1.places _ _ _ _ u' e w, i.1.places _ _ _ _ u' v' w]
  · obtain ⟨n, u⟩ := List.getElem?_of_mem m
    rcases get u with ⟨-, rfl⟩ | ⟨-, u⟩
    · have := (rides_same i h (List.mem_of_getElem? e)).2
      refine ⟨nofun, ?_⟩
      rcases ha : l.runBelow with e' | e' <;> simp only [ha, Sum.elim] at this ⊢
      · exact ⟨this.1, this.2.1, nofun⟩
      · obtain ⟨a, m, b1, b2, b3, b4, b5, b6, b7, -⟩ := this
        exact ⟨a, m, b1, by rw [← ha]; exact b2, b3, b4, b5, b6, fun p => ⟨(b7 p).1, (b7 p).2.1, trivial⟩, nofun⟩
    · exact rides_same i h (List.mem_of_getElem? u)
  · obtain ⟨n, u⟩ := List.getElem?_of_mem m
    rcases get u with ⟨-, rfl⟩ | ⟨d, u'⟩
    · cases op
    · exact d (i.1.places _ _ _ _ u' e w)

def Same (σ σ' : Mach G) : Prop :=
  lg σ' = lg σ ∧ (sh σ').edges = (sh σ).edges ∧ (sh σ').made = (sh σ).made ∧ (sh σ').tagged = (sh σ).tagged
theorem Same.trans (a : Same σ σ') (b : Same σ' σ'') : Same σ σ'' :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩
theorem same_of (e : σ'.1 = σ.1) : Same σ σ' := by unfold Same lg sh; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
theorem ok_nonce (i : Inv k g s σ) : Ok k g (down (.sec .nonce)) s σ fun y s' σ' => s' = s ∧ Still k g s σ σ' ∧ σ'.1 = σ.1 ∧
    y.length = 64 ∧ integer y ∉ σ.2.seen ∧ integer y ∈ σ'.2.seen := ok_down fun y σ' d x => by
  obtain ⟨⟨z, ⟨a1, a2⟩, a3⟩, a4⟩ := d
  have n := note_calm (x := .sec .nonce) (y := y) i.1.calm trivial trivial
  rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a4
  have h := grows_aside (σ := σ) (σ' := (σ.1, σ.2.note σ.1.1 σ.1.2.1 (.sec .nonce) y)) s rfl (fun _ m => m) (List.subset_cons_self ..)
    (fun _ m => m) (fun _ m => m) List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl (fun _ m => m) fun _ m => m
  refine ⟨rfl, still_of i h rfl rfl rfl (i.1.grow h ⟨i.1.calm.1, n⟩), rfl, a2, fun m => x (.inr (.inr ?_)), List.mem_cons_self⟩
  simp [Watch.note, m]
theorem ok_seed (i : Inv k g s σ) : Ok k g (down (.sec .seed)) s σ fun y s' σ' => s' = s ∧ Still k g s σ σ' ∧ Same σ σ' ∧
    y = (sh σ).names.length ∧ y ∈ σ'.2.seeded ∧ y < (sh σ').names.length := ok_down fun y σ' d _ => by
  obtain ⟨⟨z, ⟨a1, a2⟩, a3⟩, a4⟩ := d
  have n := note_calm (x := .sec .seed) (y := y) i.1.calm trivial trivial
  rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a2; obtain rfl := a3; obtain rfl := a4
  have h := grows_aside (σ := σ) (σ' := ((σ.1.1, { σ.1.2.1 with names := σ.1.2.1.names ++ [.inl σ.1.2.1.names.length] }, σ.1.2.2),
    σ.2.note σ.1.1 σ.1.2.1 (.sec .seed) σ.1.2.1.names.length)) s rfl (fun _ m => m) (fun _ m => m) (List.subset_cons_self ..)
    (fun _ m => m) List.prefix_rfl List.prefix_rfl (List.prefix_append ..) List.prefix_rfl (fun _ m => m) fun _ m => m
  have N := i.1.names
  refine ⟨rfl, still_of i h rfl rfl rfl (i.1.grow h ⟨i.1.calm.1, n⟩ (names := .inr ⟨fun x m => ⟨(N.1 x m).1.trans_le h.names.length_le,
    fun u => ?_, (N.1 x m).2.2⟩, fun c u => ?_⟩)), ⟨rfl, rfl, rfl, rfl⟩, rfl, List.mem_cons_self, by simp⟩
  · rcases List.mem_cons.1 u with u | u
    exacts [(N.1 x m).1.ne u, (N.1 x m).2.1 u]
  · rcases List.mem_cons.1 u with rfl | u
    exacts [by simp, (N.2 c u).trans_le h.names.length_le]
theorem same_enc (i : Inv k g s σ) (h : Party G ⊕ Bytes) : Ok k g (down (.sec (.enc h))) s σ fun _ _ σ' => Same σ σ' :=
  ok_down (fun r σ' d _ => by
    obtain ⟨-, a1, a3⟩ := d.1
    refine ⟨a3, ?_⟩
    rcases a1 with ⟨-, e⟩ | ⟨ct, -, -, e⟩
    · unfold sh; rw [e]; exact ⟨rfl, rfl, rfl⟩
    · rcases h with h | h
      · unfold sh; rw [e]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨b, e⟩ := e; unfold sh; rw [e]; exact ⟨rfl, rfl, rfl⟩) fun _ => i.1.calm.1
end MoulinMajority.Linking.Keep.Act
