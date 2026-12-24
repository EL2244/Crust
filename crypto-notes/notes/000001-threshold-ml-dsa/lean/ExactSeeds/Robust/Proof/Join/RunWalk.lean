import ExactSeeds.Robust.Proof.Join.RunSight
/-! # Paths of views along the acts -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Engine (Sight Seen Mem auditing)
open Robust.Proof (chalOf)

variable {Γ : Profile} {G : Engine Γ} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {φ : ℕ → ℕ} {u : G.Sight} {m : G.Mem noRule}
  {h h' : G.Store} {r : Request Γ} {l : List G.Lay} {y : G.Dg × G.Coins}

theorem grown_first {ρ : Rule} (m : G.Mem ρ) (k : r.attempts.length ≤ G.most) (n : r.attempts.Nodup) (l d) (f : G.Fits) :
    (walk H a s f).Grown (m.first r l d) :=
  ⟨_, .inl ⟨{ Mem.start G noRule with reqs := m.reqs, digest := m.digest }, r, l, k, n, rfl⟩, .refl⟩
theorem keep_twice (t : Vec 6 Fq) (u : G.Sight) (e : G.Msg) : u.keep t (u.keep t e) = u.keep t e := by
  funext b y; simp only [Sight.keep]; split_ifs <;> rfl
theorem takes_of (w : Walked H a s u) (e : G.Msg) (n : ¬ u.Stops (image a.2 s) y.2) (f : G.Fits) :
    (walk H a s f).Takes u (u.keep (image a.2 s) e) y := ⟨w.1, keep_twice .., n⟩
theorem next_run (q : u.task = .run r l) (e : G.Msg) (f : G.Fits) : (walk H a s f).next u e y =
    u.next (image a.2 s) e (chalOf H (a, image a.2 s) r (u.view ++ [u.said (image a.2 s) e]).head?) y := by
  simp only [Robust.Proof.Setup.next, Robust.Proof.Setup.ch, Sight.key, q, Sum.elim_inl]
theorem grown_run (w : Walked H a s u) (q : u.task = .run r l) (e : G.Msg) (n : ¬ u.Stops (image a.2 s) y.2) (f : G.Fits) :
    (walk H a s f).Grown (u.next (image a.2 s) (u.keep (image a.2 s) e)
      (chalOf H (a, image a.2 s) r (u.view ++ [u.said (image a.2 s) (u.keep (image a.2 s) e)]).head?) y) :=
  next_run q _ f ▸ Robust.Proof.Setup.Congr.grown_next (w.2 f) (takes_of w e n f)
theorem grown_audit (w : Walked H a s u) {ys} (q : u.task = .audit ys) (e : G.Msg) (n : ¬ u.Stops (image a.2 s) y.2) (f : G.Fits) :
    (walk H a s f).Grown (u.next (image a.2 s) (u.keep (image a.2 s) e) (fun _ => ([], 0)) y) := by
  have k := Robust.Proof.Setup.Congr.grown_next (w.2 f) (takes_of w e n f)
  simpa only [Robust.Proof.Setup.next, Robust.Proof.Setup.ch, Sight.key, q, Sum.elim_inr] using k
/-- A reply that refuses an attempt leaves an entry at the end of a path. -/
theorem ending_of (w : Walked H a s u) (q : u.task = .run r l) (e : G.Msg) (n : ¬ u.Stops (image a.2 s) y.2) {v : G.Sight}
    (ev : v = u.next (image a.2 s) (u.keep (image a.2 s) e)
      (chalOf H (a, image a.2 s) r (u.view ++ [u.said (image a.2 s) (u.keep (image a.2 s) e)]).head?) y)
    {b : ℕ} (o : b < r.attempts.length) (d : u.Ends (image a.2 s))
    (k : r.Refuses (v.hints (image a.2 s)) u.view (u.said (image a.2 s) (u.keep (image a.2 s) e)) b) :
    Ending H a s (⟨r, u.view ++ [u.said (image a.2 s) (u.keep (image a.2 s) e)], b⟩, v.g, v.seen b) := by
  intro f
  obtain ⟨u₀, i | ⟨z, zs, g, rfl, -⟩, p⟩ := w.2 f
  · rw [← next_run q _ f] at ev
    subst ev
    exact ⟨u₀, u, _, y, i, p, takes_of w e n f, r, b, by simp only [Sight.key, q], o, d, k, rfl⟩
  · rw [Robust.Proof.Setup.after_task p] at q
    cases q
theorem grown_auditing {z : Refusal Γ × G.Dg × G.Seen} {zs} (k : ∀ w ∈ z :: zs, Ending H a s w) {p : Local Γ}
    (o : p.MayAudit ((z :: zs).map (·.1))) (g : G.Dg × G.Coins) (f : G.Fits) : (walk H a s f).Grown (auditing (image a.2 s) z zs g) :=
  ⟨_, .inr ⟨z, zs, g, rfl, ⟨by simpa only [List.length_map] using o.2.1, by simpa only [List.map_map, comp_def] using o.2.2.1,
    fun x e x' e' => (o.2.2.2 _ (List.mem_map_of_mem e)).2.1 _ (List.mem_map_of_mem e')⟩, fun w e => k w e f⟩, .refl⟩
theorem fed_first (d : Shared φ m h h' r l) (g) : Fed φ m h h' (m.first r l g) :=
  ⟨fun _ _ q => by cases q; exact d, fun _ q => nomatch q⟩
theorem fed_next (d : Fed φ m h h' u) (t e ch y) : Fed φ m h h' (u.next t e ch y) := ⟨d.run, d.audit⟩
theorem fed_auditing {z zs} (d : ∀ w ∈ z :: zs, Served φ m h h' w.1 w.2.2) (t g) : Fed φ m h h' (auditing t z zs g) := by
  refine ⟨fun _ _ q => (nomatch q), fun ys q b x e => ?_⟩
  obtain rfl : (z :: zs).map (·.1) = ys := Engine.Task.audit.inj q
  rw [List.getElem?_map] at e
  obtain ⟨w, k, rfl⟩ := Option.map_eq_some_iff.1 e
  have := d w (List.mem_of_getElem? k)
  rw [show w = (z :: zs).getD b z by rw [List.getD_eq_getElem?_getD, k]; rfl] at this ⊢
  exact this
end ExactSeeds.Robust.Join.Proof.Runs
