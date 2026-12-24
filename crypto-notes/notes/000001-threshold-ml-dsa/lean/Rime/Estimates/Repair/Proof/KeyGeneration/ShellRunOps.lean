import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRel
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunGo
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {m : ℕ}
  {s : Box' T}
def Public' : Ora T → Prop
  | .h (.identity _) | .h (.run ..) | .h (.mac ..) | .h (.box ..) | .h (.draw ..) | .h (.dealDraw ..) => False
  | _ => True
def Pub : X T α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask z k => Public' z ∧ ∀ r, Pub (k r)
theorem pub_bind {p : X T α} {f : α → X T β} (h : Pub p) (h' : ∀ a, Pub (f a)) : Pub (p >>= f) := by
  show Pub (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw => exact h
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem pub_obind {p : Y T α} {f : α → Y T β} (h : Pub p.run) (h' : ∀ a, Pub (f a).run) : Pub (p >>= f).run :=
  pub_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem pub_pure (a : α) : Pub (pure a : Y T α).run := trivial
theorem pub_H {x : Point G} (h : Public' (T := T) (.h x)) : Pub (H (T := T) x).run := ⟨h, fun _ => trivial⟩
theorem pub_test (p : Prop) : Pub (test (T := T) p).run := by unfold test; split <;> trivial
theorem pub_need (o : Option α) : Pub (need (T := T) o).run := trivial
theorem pub_mapM {l : List ι} {f : ι → Y T α} (h : ∀ j, Pub (f j).run) : Pub (l.mapM f).run := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact pub_obind (h a) fun _ => pub_obind ih fun _ => trivial
theorem pub_all {l : List ι} {f : ι → Y T Unit} (h : ∀ j, Pub (f j).run) : Pub (all l f).run := by
  induction l with
  | nil => trivial
  | cons a l ih => exact pub_obind (f := fun _ => all l f) (h a) fun _ => ih
theorem pub_view (V : Dig) (k : ℕ) (e : Party G → Entry G) : Pub (view (T := T) V k e).run :=
  pub_obind (pub_mapM fun _ => pub_H trivial) fun _ => pub_H trivial
theorem pub_tries (key : Key) (sid : Dig) (C : PieceSet G) (l : List (Fin 64)) : Pub (pieceTries (T := T) key sid C l).run := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [pieceTries]; refine pub_obind (pub_H trivial) fun lab => ?_
    generalize PieceDist.draw _ _ = o; refine pub_obind (pub_need _) fun _ => ?_
    split_ifs; exacts [trivial, ih]
theorem pub_piece (x : Key) (sid : Dig) (C : PieceSet G) : Pub (piece (T := T) x sid C).run :=
  pub_obind (pub_H trivial) fun _ => pub_tries ..
theorem pub_seedId (x : Key) (sid : Dig) (C : PieceSet G) : Pub (seedId (T := T) x sid C).run := pub_obind (pub_H trivial) fun _ => trivial
theorem reads_pub {z : Ora T} (h : Public' z) : reads g i z = g (.inl z) := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> first | rfl | exact h.elim
theorem route_pub {z : Ora T} (h : Public' z) : route i m z = pub z := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> first | rfl | exact h.elim
theorem ev_pub (z : Ora T) : ev g ((pub z).serve (answer C' ld 0) s) = some (g (.inl z), s) := by
  refine (congrArg (ev g) (bind_pure (answer C' ld 0 (.pub z) s))).trans ?_
  rw [answer, ask_zero, ev_map]; rfl
theorem text_pub {p : Y T α} (h : Pub p.run) (a : Party G) : wr g C' ld (text i m p) s = (Hop.eval (reads g a) p.run).map (·, s) := by
  have key (q : X T (Option α)) (h : Pub q) : ev g ((q.via (route i m)).serve (answer C' ld 0) s) = some (Hop.eval (reads g a) q, s) := by
    induction q with
    | ret b => rfl
    | draw => exact h.elim
    | ask z k ih =>
      rw [show (Prog.ask z k).via (route i m) = route i m z >>= fun r => (k r).via (route i m) from rfl, ev_serve_bind, route_pub h.1,
        ev_pub, Option.bind_some, ih _ (h.2 _), eval_ask, reads_pub h.1]
  exact congrArg (Option.bind · fun r => r.1.map (·, r.2)) (key p.run h)
theorem eval_pub {p : X T α} (h : Pub p) (a b : Party G) : Hop.eval (reads g a) p = Hop.eval (reads g b) p := by
  induction p with
  | ret => rfl
  | draw => exact h.elim
  | ask z k ih => rw [eval_ask, eval_ask, reads_pub h.1, reads_pub h.1]; exact ih _ (h.2 _)
theorem text_bind (p : Y T α) (f : α → Y T β) : text i m (p >>= f) = text i m p >>= fun a => text i m (f a) := by
  refine (Hop.via_bind _ p.run _).trans (congrArg _ (funext fun o => ?_)); cases o <;> rfl
theorem text_map (f : α → β) (p : Y T α) : text i m (f <$> p) = f <$> text i m p := by
  rw [map_eq_pure_bind, text_bind, map_eq_pure_bind]; rfl
theorem text_H {x : Point G} (h : Public' (T := T) (.h x)) : wr g C' ld (text i m (H x)) s = some (at' g x, s) :=
  (text_pub (pub_H h) i).trans (by simp [H, reads_pub h, at'])

def Has (g : (z : Ora T ⊕ Cell G) → Below T z) (s : Box' T) (m : ℕ) (σ rs : Dig) : Prop := ∃ a x pid,
  s.made m = some (a, x) ∧ s.pid = some pid ∧ σ = g (.inr (.seed a (.run pid x))) ∧ rs = at' g (.draw σ pid .role)
variable {σ rs : Dig}
theorem eo_drawOf (h : Has g s m σ rs) (V : Dig) (x : DrawName G) : eo g (drawOf 0 s m V x) = some (at' g (.draw σ V x)) := by
  obtain ⟨a, y, pid, h1, h2, rfl, -⟩ := h; simp [drawOf, h1, h2, at', base, cell, call]
theorem eo_dealOf (h : Has g s m σ rs) (x : Deal G) : eo g (dealOf 0 s m x) = some (at' g (.dealDraw rs x)) := by
  have := eo_drawOf h; obtain ⟨a, y, pid, h1, h2, -, rfl⟩ := h; simp [dealOf, h2, this, at', base, call]
theorem eo_starOf {ms : Party G → ℕ} (h : Has g s (ms i) σ rs) (hs : s.star = some ms) (hi : Honest i) : eo g (starOf s i) = some (ms i) := by
  obtain ⟨a, y, pid, h1, -⟩ := h; simp [starOf, eo_must g hi, hs, h1]
theorem eo_kemOf (h : Has g s m σ rs) {V : Dig} (hk : s.kem m = some V) : eo g (kemOf 0 s m) = some (G.W.kem.gen (at' g (.draw σ V .kem))) := by
  simp [kemOf, hk, eo_drawOf h]
theorem eo_seedsOf {l : List (PieceSet G)} {mC : PieceSet G → ℕ} {rest : PieceSet G → Key} {rsC : PieceSet G → Dig}
    (h : ∀ C ∈ l, C ∈ cover C' → ∃ σ, Has g s (mC C) σ (rsC C)) : eo g (seedsOf C' 0 s l mC rest) =
      some (l.map fun C => if C ∈ cover C' then at' g (.dealDraw (rsC C) (.seed C)) else rest C) := by
  refine eo_mapM g fun C hC => ?_
  by_cases c : C ∈ cover C'
  · obtain ⟨σ, hs⟩ := h C hC c; simp only [if_pos c]; exact eo_dealOf hs _
  · simp only [if_neg c]; rfl
theorem eo_hidAt {st : Stem G} {mC : PieceSet G → ℕ} {rest : PieceSet G → Key} {x : List Key}
    (h : eo g (seedsOf C' 0 s st.places mC rest) = some x) : eo g (hidAt C' 0 s st mC rest) = ev g (st.plain x) := by
  rw [hidAt, if_neg fun c => absurd c.1 (by decide)]
  exact (eo_bind g _ _).trans (by rw [h, Option.bind_some, eo_up])
theorem ev_plain_piece (sid : Dig) (C : PieceSet G) (x : List Key) :
    ev g (Stem.plain (T := T) (.piece sid C) x) = some (at' g (.pieceKey (x.getD 0 0) sid C)) := rfl
theorem ev_plain_dealt (pid : Dig) (a j : Party G) (x : List Key) :
    ev g (Stem.plain (T := T) (.dealt pid a j) x) = some (at' g (.dealDigest pid a j x)) := rfl
theorem text_via {x : Point G} {y : Op T} {r : y.Value × Box' T} (o : Open s) (h : eo g (act C' ld 0 s y) = some r) (f : Option y.Value → x.Ans)
    (e : (route i m (.h x)).serve (answer C' ld 0) s = refuse C' ld 0 s y >>= fun a => pure (f a.1, a.2)) :
    wr g C' ld (text i m (H x)) s = some (f (some r.1), r.2) := by
  have : (text (T := T) i m (H x)).run = route i m (.h x) >>= fun a => pure (some a) := rfl
  rw [wr, this, ev_serve_bind, e, ev_bind, ev_refuse o y h]; rfl
theorem text_host (o : Open s) (k : Key) : wr g C' ld (text i m (H (.identity k))) s = some (g (.inr (.seed i .host)), s) :=
  text_via (g := g) (C' := C') (ld := ld) (i := i) (m := m) (x := .identity k)
    (y := .own i .host) (r := (g (.inr (.seed i .host)), s)) o (by simp [act, cell, call]) (fun v => v.getD 0) rfl
theorem text_sig (o : Open s) (h : Has g s m σ rs) (k V : Dig) : wr g C' ld (text i m (H (.draw k V .sig))) s = some (at' g (.draw σ V .sig), s) :=
  text_via (g := g) (C' := C') (ld := ld) (i := i) (m := m) (x := .draw k V .sig)
    (y := .draw m V .sig) (r := (at' g (.draw σ V .sig), s)) o (by simp [act, eo_drawOf h]) (fun v => v.getD 0) rfl
theorem text_seed (o : Open s) (h : Has g s m σ rs) (k : Dig) {C : PieceSet G} (hC : C ∉ cover C') :
    wr g C' ld (text i m (H (.dealDraw k (.seed C)))) s = some (at' g (.dealDraw rs (.seed C)), s) :=
  text_via (g := g) (C' := C') (ld := ld) (i := i) (m := m) (x := .dealDraw k (.seed C))
    (y := .deal m (.seed C)) (r := (at' g (.dealDraw rs (.seed C)), s)) o (by simp [act, eo_dealOf h, Late, hC, must]) (fun v => v.getD 0) rfl
def Placed (s : Box' T) (ms : Party G → ℕ) (i : Party G) (m : ℕ) : Prop := s.star = some ms ∧ ms i = m ∧ Honest i ∧ ∀ a, Honest a → ms a = m → a = i
theorem text_si {ms : Party G → ℕ} (o : Open s) (h : Has g s m σ rs) (t : Placed s ms i m) (n : i ≠ ld) (k V : Dig) :
    wr g C' ld (text i m (H (.dealDraw k (.opening V)))) s = some (at' g (.dealDraw rs (.opening V)), { s with past := m :: s.past }) := by
  refine text_via (g := g) (C' := C') (ld := ld) (i := i) (m := m) (x := .dealDraw k (.opening V))
    (y := .deal m (.opening V)) (r := (at' g (.dealDraw rs (.opening V)), { s with past := m :: s.past })) o ?_ (fun v => v.getD 0) rfl
  have := eo_dealOf (s := { s with past := m :: s.past }) h (.opening V)
  simp only [act, eo_bind, eo_map, Late]
  rw [eo_must]
  · simp [this]
  · exact ⟨nofun, fun ms' e a ha b _ => ⟨by cases t.1.symm.trans e; rw [t.2.2.2 a ha b]; exact n, trivial⟩⟩
theorem text_enc (o : Open s) (h : Has g s m σ rs) {j : Party G} (n : ¬ Honest j) (k V : Dig) (ek : G.W.kem.EK) :
    wr g C' ld (text i m (H (.draw k V (.m (number j) ek)))) s = some (at' g (.draw σ V (.m (number j) ek)), { s with past := m :: s.past }) := by
  refine text_via (g := g) (C' := C') (ld := ld) (i := i) (m := m) (x := .draw k V (.m (number j) ek))
    (y := .draw m V (.m (number j) ek)) (r := (at' g (.draw σ V (.m (number j) ek)), { s with past := m :: s.past })) o ?_ (fun v => v.getD 0) rfl
  have := eo_drawOf (s := { s with past := m :: s.past }) h V (.m (number j) ek)
  simp only [act, eo_bind, eo_map]
  rw [eo_must]
  · simp [this]
  · intro ms' _ a b _ hb _ e; exact n (Fin.ext (Nat.add_right_cancel e) ▸ hb)
end Rime.Estimates.Repair.Still.Keygen.Shell.On
