import MoulinMajority.Sealed.Identify.Proof.BatchPlan
import MoulinMajority.Sealed.Identify.Proof.CarriesWalk
/-! # Under the reduction, an identifier names one session of the game -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (Room types)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}

/-- Two batch runs with one identifier in their first reply lie in one session. -/
def OneSession (w : World G) : Prop := ∀ a ∈ w.runs, ∀ b ∈ w.runs, (∃ S key K, a.transcript.task = .batch S key K) → (∃ S key K, b.transcript.task = .batch S key K) →
  a.transcript.past ≠ [] → b.transcript.past ≠ [] → (a.transcript.reply 1).sid = (b.transcript.reply 1).sid → a.transcript.sid = b.transcript.sid
namespace Root
theorem Held.one {L N} {w : World G} (h : Held L N w) : OneSession w := fun a ma b mb ta tb pa pb e => by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 pa)
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 pb)
  have first {d : Transcript G} {r} (u : d.past.getLast? = some r) : d.reply 1 = r := by
    rw [Transcript.reply, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, List.head?_reverse, u]; rfl
  rw [first hr, first hr'] at e
  obtain ⟨u, v⟩ := Prod.mk.inj (Option.some.inj ((h.root a ma ta r hr).symm.trans (e ▸ h.root b mb tb r' hr')))
  simp only [Transcript.sid, hr, hr', Option.map_some, u, v, e]
/-- No run is a batch. -/
def Bare (w : World G) : Prop := ∀ a ∈ w.runs, ¬ ∃ S key K, a.transcript.task = .batch S key K
theorem bare_driver (p : Sessions.Moves G β) : Law.Calls Sessions.startsBatch p 0 → ∀ w, Bare w → Wo (p.via (Sealed.move ·)) w fun _ w' => Bare w' := by
  induction p with
  | ret a => exact fun _ _ h => h
  | draw q k ih => exact fun c w h b m => ih b (c b m) w h
  | ask x k ih =>
    refine fun c w h y w' m => ih y (Law.calls_mono (c.2 y) (Nat.sub_le ..)) w' fun a ma => ?_
    have put {c : ℕ} {a₀ b} (ha : w.runs[c]? = some a₀) (e : w'.runs = w.runs.set c b) (v : b.transcript.task = a₀.transcript.task) :
        ¬ ∃ S key K, a.transcript.task = .batch S key K := by
      rw [e] at ma
      rcases List.mem_or_eq_of_mem_set ma with ma | rfl
      exacts [h a ma, v ▸ h a₀ (List.mem_of_getElem? ha)]
    cases x with
    | look => exact h a (m.2 ▸ ma)
    | online => exact h a ((show w'.runs = w.runs from m) ▸ ma)
    | start j t =>
      rcases m with m | ⟨a₀, m, e⟩
      · exact h a (m ▸ ma)
      rw [m] at ma
      rcases List.mem_append.1 ma with ma | ma
      · exact h a ma
      · cases List.mem_singleton.1 ma
        rintro ⟨S, key, K, u⟩
        rw [e] at u; cases u
        exact absurd c.1 (by simp [Sessions.startsBatch])
    | abort =>
      rcases m with m | ⟨a₀, ha, m⟩
      exacts [h a (m ▸ ma), put ha m rfl]
    | reply =>
      rcases m with m | ⟨a₀, b, ha, -, m, e | e⟩
      exacts [h a (m.1 ▸ ma), put ha m (by rw [e.1]), put ha m (by rw [e])]
theorem top_first (quiet : Law.Calls Sessions.startsBatch D.driver 0) : Wo (first D) (GameState.init (G := G)).1 fun r w => Top r.2 w := by
  refine Wo.bind ((bare_driver _ quiet _ fun _ m => absurd m List.not_mem_nil).mono fun ⟨v, keep⟩ w h => ?_)
  have held : Held [] (fun _ => False) w := ⟨fun a m t => (h a m t).elim, nofun, nofun⟩
  refine (held.pay (P := fun r : Start D × Books D => In [] (fun _ => False) r.2) ?_).mono fun _ _ u => u.1.top u.2
  exact Pay.bind (n := 0) (m := 0) (free_online _) fun _ _ => Pay.bind (n := 0) (m := 0) (Free.mapM _ fun _ => Free.map fun _ _ => trivial) fun _ _ =>
    Pay.bind (n := 0) (m := 0) (P := fun _ => True) (fun _ _ => trivial) fun _ _ => .ret ⟨rfl, nofun⟩
end Root
/-- A verdict may assume this, and that each kept key was reported. -/
theorem rooted_by (quiet : Law.Calls Sessions.startsBatch D.driver 0) (rep : Reported D) {pick : Pick D α (List KeyInfo × β)} (keys : ∀ a l b, (pick a l b).1 = b.log.pub.1)
    {ver ver' : List KeyInfo × β → GameState G → X Bool}
    (h : ∀ o y z, (∀ key ∈ y.1, ∃ j, (j, key) ∈ z.2.reports) → OneSession z.1 → fixed o (ver y z) true ≤ fixed o (ver' y z) true) (A : Threshold.Adversary (layered D) α) :
    (gameOn ver).chance ((unlayerBy D pick).run A) ≤ (gameOn ver').chance ((unlayerBy D pick).run A) := by
  have : ∀ z : (unlayerBy D pick).Z ⊕ Ora, Countable (Two (unlayerBy D pick).V Ora.Ans z) := Core.countable_below (G := G)
  have := Core.countable_below (G := G)
  have start (g : (z : Cell G ⊕ Ora) → Below G z) : Linking.Mch.At g (fun y : Start D × (Books D × Shelf G) × GameState G => Root.Top y.2.1.1 y.2.2.1)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve route {}).serve (floor G) GameState.init) := by
    rw [Common.serve_map]; exact at_map (at_map ((Root.top_first quiet).sound g {}))
  have step (g : (z : Cell G ⊕ Ora) → Below G z) (x) (s : (Books D × Shelf G) × GameState G) (t : Root.Top s.1.1 s.2.1) :
      Linking.Mch.At g (fun y : Threshold.Move.Reply x × (Books D × Shelf G) × GameState G => Root.Top y.2.1.1 y.2.2.1) ((fun r => (r.1.1, r.1.2, r.2)) <$>
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1.1).serve route s.1.2).serve (floor G) s.2) := by
    rw [Common.serve_map]; exact at_map (at_map ((Root.top_front x t).sound g _))
  rw [gameOn, gameOn, comp_on, comp_on]
  refine on_le _ (fun _ s s' => s = s' ∧ Told s ∧ Root.Top s.1.1 s.2.1) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, told_start rep g y m, start g y m⟩)
    (fun g x s s' F F' ⟨e, t, u⟩ h => e ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, told_host g x s t y m, step g x s u y m⟩) (fun g a s s' ⟨e, t, u⟩ => ?_) A
  subst e
  let y := pick a (s.2.2.tags, s.2.2.runs.map (·.log.head?.elim .other (·.1.step)), s.2.2.stored.map fun y => (y.1, y.2.1)) s.1.1
  show fixed g (second (ver y s.2)) true ≤ fixed g (second (ver' y s.2)) true
  rw [fixed_second', fixed_second']
  exact h _ _ _ (fun key m => t key (keys _ _ _ ▸ m)) (Root.Held.one u)
end MoulinMajority.Sealed.Identify
