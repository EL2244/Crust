import Graupel.Moves.Proof.SoundWorld
/-! # What the stores do at a fixed table -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-! ## The needs of a store -/
theorem secret_value {v : Vault L kem} {h k} {x : PrfIn kem.CT} {y} (e : Ends C.T ((tabled call).secret v h k x) y) (p : Plain x) :
    y = value C h x := by
  cases x <;> first | exact p.elim | (rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> exact e)
theorem asks {k} {x : PrfIn kem.CT} {z} (e : Ends C.T (w.v.ask (tabled call) k x) z) :
    Asks C k x w z.1 (w.note (.asked k x)) ∧ z.2 = w.v.note (.asked k x) := by
  obtain ⟨y, e', rfl⟩ := (ends_map ..).1 e
  exact ⟨⟨rfl, fun h m p => by rw [Option.mem_def.1 m] at e'; exact secret_value e' p⟩, rfl⟩
/-- The events that were logged between two states. -/
def Logged (w w' : World E L kem) : Prop := ∃ new, w'.v.log = new ++ w.v.log ∧ w'.l = new.map .event ++ w.l
theorem Logged.refl (w : World E L kem) : Logged w w := ⟨[], rfl, rfl⟩
theorem Logged.note (w : World E L kem) (e) : Logged w (w.note e) := ⟨[e], rfl, rfl⟩
theorem Logged.trans (h : Logged w w') (h' : Logged w' w'') : Logged w w'' :=
  let ⟨a, u, v⟩ := h; let ⟨b, u', v'⟩ := h'; ⟨b ++ a, by simp [u, u'], by simp [v, v']⟩
theorem supply_spec {ek} {x : Need L kem.CT} {z} (e : Ends C.T (supply (tabled call) s ek x w.v) z) :
    ∃ u, needs C s ek x w z.1 u ∧ u.v = z.2 ∧ Logged w u := by
  rcases x with ⟨u, k, x⟩ | ⟨d, u⟩ | c
  · simp only [supply, Vault.read] at e
    simp only [needs]
    generalize w.v.label s u = o at e ⊢
    rcases o with _ | h
    · obtain ⟨y, e', rfl⟩ := (ends_map ..).1 e
      exact ⟨_, (asks e').1, (asks e').2.symm, .note ..⟩
    · by_cases n : w.v.Hidden h
      · simp only [if_pos n] at e ⊢
        obtain ⟨y, e', rfl⟩ := (ends_map ..).1 e
        refine ⟨_, ⟨rfl, secret_value e'⟩, ?_⟩
        cases x <;> first | exact ⟨rfl, .note ..⟩ | exact ⟨rfl, .refl _⟩
      · simp only [if_neg n] at e ⊢
        obtain ⟨y, e', rfl⟩ := (ends_map ..).1 e
        have := asks (w := w.note (.used h k x false)) e'
        exact ⟨_, this.1, this.2.symm, (Logged.note ..).trans (.note ..)⟩
  · cases e; exact ⟨_, ⟨rfl, rfl⟩, rfl, .note ..⟩
  · obtain ⟨y, e', rfl⟩ := (ends_map ..).1 e
    exact ⟨w, ⟨e', rfl⟩, rfl, .refl _⟩
theorem supplied {α : Type} {ek} {p : Prog (Need L kem.CT) Need.Ans α} {P : α → World E L kem → Prop} (m : Must (needs C s ek) p P w) {z}
    (e : Ends C.T (p.serve (supply (tabled call) s ek) w.v) z) : ∃ u, P z.1 u ∧ u.v = z.2 ∧ Logged w u := by
  induction p generalizing w with
  | ret a => cases e; exact ⟨w, m, rfl, .refl _⟩
  | draw q k ih => exact e.elim fun b e => ih b (m b) e
  | ask x k ih =>
    obtain ⟨y, a, e⟩ := (ends_bind (supply (tabled call) s ek x w.v) _ z).1 e
    obtain ⟨u, n, v, g⟩ := supply_spec a
    obtain ⟨u', f, v', g'⟩ := ih y.1 (m _ u n) (v ▸ e)
    exact ⟨u', f, v', g.trans g'⟩

/-! ## The calls -/
/-- The events that a call adds after those of its reads. -/
def closing (s : Seat L) (g : Ring kem) : KeyCall L kem.CT → List (Mark L kem.CT)
  | .keep _ _ _ share N => [.event (.recorded (.record share fun j => if j.val < N then some (if j = s.2 then 0 else g.held j) else none))]
  | _ => []
theorem after_log (v u : Vault L kem) (g : Ring kem) (x : KeyCall L kem.CT) :
    ∃ new, (v.after u s g x).log = new ++ u.log ∧ new.map .event = closing s g x := by
  cases x with
  | link r me k tid got => refine ⟨[], ?_, rfl⟩; simp only [Vault.after]; split <;> rfl
  | keep => exact ⟨[_], rfl, rfl⟩
  | _ => exact ⟨[], rfl, rfl⟩
theorem does_iff {x : Door L kem} {y v l v' l'} (h : Does C x (v, l) y (v', l')) :
    Ends C.T (stores C.F (tabled call) x v) (y, v') ∧ l' = ledger C.F l v v' x y := by
  obtain ⟨z, e, q⟩ := (ends_map ..).1 h
  cases q; exact ⟨e, rfl⟩
theorem ledger_eq {x : Door L kem} {y l} {v v' : Vault L kem} {new} (e : v'.log = new ++ v.log) :
    ledger C.F l v v' x y = noted C.F v v' x y ++ new.map .event ++ warned l v x ++ l := by
  simp [ledger, e]
/-- A call of a machine runs its store on the needs, from the ledger with the warnings. -/
theorem key_spec {ek} {x : KeyCall L kem.CT} {y : x.Ans} {v' l'} (h : Does C (.key s ek x) (w.v, w.l) y (v', l'))
    {P : x.Ans × Ring kem → World E L kem → Prop}
    (m : Must (needs C s ek) (store C.F s.2 x (w.v.ring s)) P { w with l := warned w.l w.v (.key s ek x) ++ w.l }) :
    ∃ g u, P (y, g) u ∧ v' = w.v.after u.v s g x ∧ l' = noted C.F w.v v' (.key s ek x) y ++ closing s g x ++ u.l := by
  obtain ⟨e, rfl⟩ := does_iff h
  obtain ⟨z, e, q⟩ := (ends_map ..).1 e
  obtain ⟨u, f, v, new, a, b⟩ := supplied m e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
  obtain ⟨more, c, d⟩ := after_log (s := s) w.v z.2 z.1.2 x
  refine ⟨z.1.2, u, f, by rw [v], ?_⟩
  rw [ledger_eq (new := more ++ new) (by rw [c, ← v, a, List.append_assoc]), b, ← d]
  simp
theorem ask_spec {k x y v' l'} (h : Does C (.ask k x) (w.v, w.l) y (v', l')) :
    v' = w.v.note (.asked k x) ∧ l' = .event (.asked k x) :: w.l := by
  obtain ⟨e, rfl⟩ := does_iff h
  obtain rfl : v' = _ := (asks e).2
  exact ⟨rfl, ledger_eq (new := [_]) rfl⟩
theorem join_spec {rid b y v' l'} (h : Does C (.join rid b) (w.v, w.l) y (v', l')) : v' = w.v.join rid b ∧ l' = .joined rid :: w.l := by
  obtain ⟨e, rfl⟩ := does_iff h
  cases e; exact ⟨rfl, ledger_eq (new := []) rfl⟩
theorem fall_spec {share y v' l'} (h : Does C (.fall s share) (w.v, w.l) y (v', l')) :
    let u := (w.v.origin s).elim w fun o => w.note (.used (.hk s) (w.v.ring s).hk
      (.coinKey o.2.1 (record C.F s.2 share o.2.2 (w.v.ring s).held)) true)
    v' = { u.v with fallen := insert s w.v.fallen } ∧ l' = .fell s :: u.l := by
  obtain ⟨e, rfl⟩ := does_iff h
  simp only [stores, ends_pure, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  rcases w.v.origin s with _ | o
  · exact ⟨rfl, ledger_eq (new := []) rfl⟩
  · exact ⟨rfl, ledger_eq (new := [_]) rfl⟩
theorem pick_spec {keys y v' l'} (h : Does C (.pick keys) (w.v, w.l) y (v', l')) :
    let g s := picked (· ∈ w.v.fallen) keys s (w.v.start s); v' = { w.v with ring := g, start := g } ∧ l' = w.l := by
  obtain ⟨e, rfl⟩ := does_iff h
  cases e; exact ⟨rfl, ledger_eq (new := []) rfl⟩
theorem serving_key {ek b} (x : KeyCall L kem.CT) (t : Trace E L) : serving C.F C.handle s ek b (.key x) t = (·, grown t x) <$>
    if (grown t x).Alive C.F C.handle then (match x with | .point _ me _ rid _ => door (.join rid (b ∧ me.val < 128)) | _ => pure ()) >>=
      fun _ => door (.key s ek x) else pure (Classical.arbitrary _) := by
  rcases x with ⟨_, _ | _ | ⟨_, _, u, _⟩⟩ | ⟨_, _, d, _⟩ | _ | _ | _ | _ | _ | _ <;> first | (cases u <;> rfl) | (cases d <;> rfl) | rfl
/-- One call of a party's code under serving. -/
theorem serving_spec {q ek b} (x : Ask E L kem.CT) (w : World E L kem) :
    Must (atop Oracles.Ans (Does C)) (serving C.F C.handle s ek b x w.tr)
      (fun y z => ∃ u : World E L kem, (u.tr = y.2 ∧ u.v = z.1 ∧ u.l = z.2) ∧ serves C s r q ek b x w y.1 u) (w.v, w.l) := by
  rcases x with z | x | x
  · rintro y _ rfl; exact ⟨w, ⟨rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨hashed C s r w x, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · rw [serving_key]
    refine (Must.map_iff ..).2 (Must.ite (fun a => ?_) fun a => ?_)
    · have last (y) (z : Vault L kem × List (Mark L kem.CT)) (h : Does C (.key s ek x) ((joins b w x).v, (joins b w x).l) y z) :
          ∃ u : World E L kem, (u.tr = grown w.tr x ∧ u.v = z.1 ∧ u.l = z.2) ∧ serves C s r q ek b (.key x) w y u :=
        ⟨⟨_, z.1, z.2, entered s r q w z.1 x y⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, (if_pos a).mpr h⟩
      cases x with
      | point r' me k rid pad =>
        rintro _ ⟨v, l⟩ h
        obtain ⟨rfl, rfl⟩ := join_spec h
        exact last
      | _ => exact last
    · exact ⟨⟨_, w.v, w.l, entered s r q w w.v x _⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, (if_neg a).mpr ⟨rfl, rfl⟩⟩
/-- A party's code under serving, over these stores and any answers of the oracles. -/
theorem served {α : Type} {q ek b} {p : Reshare.Steps E L kem.CT α} {P : α → World E L kem → Prop} (m : Must (serves C s r q ek b) p P w) :
    Must (atop Oracles.Ans (Does C)) (p.serve (serving C.F C.handle s ek b) w.tr)
      (fun y z => ∃ g, P y.1 ⟨y.2, z.1, z.2, g⟩) (w.v, w.l) := by
  refine (Must.serve (fun t z (u : World E L kem) => u.tr = t ∧ u.v = z.1 ∧ u.l = z.2) ?_ ⟨rfl, rfl, rfl⟩ m).mono ?_
  · rintro x _ ⟨_, _⟩ u ⟨rfl, rfl, rfl⟩; exact serving_spec x u
  · rintro ⟨a, _⟩ ⟨_, _⟩ ⟨u, ⟨rfl, rfl, rfl⟩, f⟩; exact ⟨u.g, f⟩

/-! ## A fixed string for the draw of a step -/
section
variable {Q α β : Type} {R : Q → Type} (string : Seed)
theorem fed_bind (p : Prog Q R α) (f : α → Prog Q R β) : fed string (p >>= f) = fed string p >>= fun a => fed string (f a) := by
  induction p with
  | ret a => rfl
  | draw d k ih =>
    rw [Prog.draw_seq]; simp only [fed]; split
    · exact ih _
    · exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem fed_map (p : Prog Q R α) (f : α → β) : fed string (f <$> p) = f <$> fed string p := fed_bind string p fun a => pure (f a)
/-- A bound on all draws holds for a fixed string. -/
theorem Must.fed {σ : Type} {H : Host R σ} {p : Prog Q R α} {P : α → σ → Prop} {t : σ}
    (h : Must H p P t) : Must H (fed string p) P t := by
  induction p generalizing t with
  | ret a => exact h
  | draw u k ih =>
    unfold Moves.fed; split
    · exact ih _ (h _)
    · exact fun b => ih b (h b)
  | ask x k ih => exact fun y t' e => ih y (h y t' e)
end
end Graupel.Reshare.Moves.Sound
