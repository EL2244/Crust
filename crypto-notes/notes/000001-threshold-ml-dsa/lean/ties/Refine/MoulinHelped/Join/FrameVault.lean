import Refine.MoulinHelped.Join.FrameCore
import Refine.MoulinHelped.Join.Stop
open MoulinHelped
noncomputable section
namespace Refine.Helped.Frame
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} (k : Kit G) (X : Tables) (ch : Pick) {a : Option (ℕ ⊕ ℕ)}

abbrev Under (G : Setup) := GameState G × Safe G × KemState G
def Below (a : Option (ℕ ⊕ ℕ)) (b b' : Under G) : Prop := Core a b.1 b'.1 ∧ Grown b.2.1 b'.2.1 ∧ b'.2.2.1 = b.2.2.1
theorem Below.refl (a) (b : Under G) : Below a b b := ⟨.refl .., .refl _, rfl⟩
theorem Below.trans {x y z : Under G} (h : Below a x y) (h' : Below a y z) : Below a x z :=
  ⟨⟨h.1.1.trans h'.1.1, h.1.2.trans h'.1.2⟩, h.2.1.trans h'.2.1, h'.2.2.trans h.2.2⟩

theorem runP_keeps {Q σ : Type} {R : Q → Type} {ans : (q : Q) → σ → Feed → R q × σ × Feed} {I : σ → Prop}
    (h : ∀ q s f, I s → I (ans q s f).2.1) (p : Prog Q R α) (s : σ) (f : Feed) (hs : I s) : I (runP ch ans p s f).2.1 := by
  induction p generalizing s f with
  | ret a => exact hs
  | draw p k ih => unfold runP; split; split; all_goals exact ih _ _ _ hs
  | ask q k ih => exact ih _ _ _ (h q s f hs)
theorem ring_seeds (x : KemCall G) (r : KemState G) (f : Feed) : (ringAt k ch x r f).2.1.1 = r.1 := by
  refine Alw.runC (P := fun y : x.Reply × KemState G => y.2.1 = r.1) ?_ ch _ () f
  cases x with
  | enc h => simp only [KemCall.answer]; split; exacts [.all _ fun _ => rfl, .pure rfl]
  | dec h ct => exact .pure rfl

def Lows (a : Option (ℕ ⊕ ℕ)) (p : Low G α) : Prop := ∀ b f, Below a b (runC ch (lowAt k X ch) p b f).2.1
variable {k X ch}
theorem Lows.pure (v : α) : Lows k X ch a (Pure.pure v) := fun b _ => .refl a b
theorem Lows.bind {p : Low G α} {g : α → Low G β} (h : Lows k X ch a p) (hg : ∀ v, Lows k X ch a (g v)) : Lows k X ch a (p >>= g) :=
  fun b f => by rw [Msg.runC_bind]; exact (h b f).trans (hg _ _ _)
theorem Lows.map {p : Low G α} (h : Lows k X ch a p) (g : α → β) : Lows k X ch a (g <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => .pure _
theorem Lows.seq {p : Low G (α → β)} {q : Low G α} (h : Lows k X ch a p) (hq : Lows k X ch a q) : Lows k X ch a (p <*> q) := by
  rw [seq_eq_bind_map]; exact h.bind fun _ => hq.map _
theorem Lows.mapM {g : α → Low G β} (h : ∀ x, Lows k X ch a (g x)) : ∀ l : List α, Lows k X ch a (l.mapM g)
  | [] => .pure _
  | x :: l => by rw [List.mapM_cons]; exact (h x).bind fun _ => (Lows.mapM h l).bind fun _ => .pure _
theorem Lows.safe (x : SecretCall G) : Lows k X ch a (safely x) := fun b f =>
  ⟨.refl .., (safe_answer k b.2.1 x).runP ch _ _ _, by
    refine runP_keeps ch (I := fun r : KemState G => r.1 = b.2.2.1) (fun q s f e => ?_) (b.2.1.answer k true x) b.2.2 f rfl
    cases q
    exacts [(ring_seeds k ch _ s f).trans e, e]⟩
theorem Lows.core {x : StepCall G} (h : ∀ z, Alw (fun y => Core a z y.2) (x.answer z)) : Lows k X ch a (bare x) := fun b _ =>
  ⟨(h b.1).runC ch _ _ _, .refl _, rfl⟩
theorem Lows.arc (l : Link G) (o i j : Party G) : Lows k X ch a (l.streamsFor o i j) := by
  unfold Link.streamsFor
  refine (Lows.mapM (fun u => .seq (.map ?_ _) ?_) _).bind fun _ => .pure _ <;> dsimp only <;> split_ifs <;>
    first | exact .safe _ | exact .pure _
theorem Lows.seeds (l : Link G) (c d) : Lows k X ch a (l.discloseSeeds false c d) := by
  unfold Link.discloseSeeds; exact (Lows.mapM (fun _ => by exact .safe _) _).map _
theorem Lows.pads (l : Link G) : Lows k X ch a (l.pads false) :=
  (Lows.mapM (fun _ => .seq (.map (.safe _) _) (.safe _)) _).map _

variable (k X ch) in
def Calm (a : Option (ℕ ⊕ ℕ)) (x : Vault G) : Prop := ∀ b f, Below a b (vaultAt k X ch x b f).2.1
theorem calm_sec (x : SecretCall G) (h) : Calm k X ch a (.sec x h) := Lows.safe x
theorem calm_audit (l b) : Calm k X ch a (.audit l b) := Lows.seeds l _ _
theorem calm_ora (z) : Calm k X ch a (.ora z) := fun b _ => .refl a b
theorem vault_look (b : Under G) (f : Feed) :
    (vaultAt k X ch .look b f).2 = (b, f) ∧ (vaultAt k X ch .look b f).1.1.length = b.1.2.runs.length := ⟨rfl, List.length_map _⟩
theorem vault_count (b : Under G) (f : Feed) : vaultAt k X ch .count b f = (b.1.1.runs.length, b, f) := rfl
theorem calm_step (l : Link G) (r p) : Calm k X ch (some l.runBelow) (.step l r p) := by
  show Lows k X ch _ (Vault.answer false (.step l r p))
  simp only [Vault.answer]
  rcases l.runBelow with e | e
  · refine (Lows.mapM (fun j => .seq (.map (.arc l _ _ _) _) (.arc l _ _ _)) _).bind fun _ => ?_
    split_ifs <;> refine Lows.bind (by first | exact .pure _ | exact .mapM (fun _ => by exact .safe _) _) fun _ => ?_ <;>
      exact Lows.bind (by first | exact .pure _ | exact .safe _) fun _ => .core (core_reply e _ _ _ _)
  · dsimp only [Sum.elim_inr]
    split
    exacts [(Lows.pads l).bind fun _ => .core (core_onward e r _), .core (core_next e r p)]
theorem vault_start (j t) (b : Under G) (f : Feed) : let y := vaultAt k X ch (.start j t) b f
    Below a b y.2.1 ∧ ∀ m, y.1 = .sent m → b.1.1.runs.length < y.2.1.1.1.runs.length :=
  have h := (core_start a j t b.1).runC ch (fun q (_ : Unit) f => (X.ora q, (), f)) () f
  ⟨⟨h.1, .refl _, rfl⟩, h.2⟩
theorem vault_online (e ts m) (b : Under G) (f : Feed) : let y := vaultAt k X ch (.sign e ts m) b f
    Below (some (.inr e)) b y.2.1 ∧ ∀ m, y.1 = .sent m → b.1.2.runs.length < y.2.1.1.2.runs.length :=
  have h := (core_online e ts m b.1).runC ch (fun q (_ : Unit) f => (X.ora q, (), f)) () f
  ⟨⟨h.1, .refl _, rfl⟩, h.2⟩
theorem vault_brief (l : Link G) (e ts m) (b : Under G) (f : Feed) : let y := vaultAt k X ch (.fastSign l e ts m) b f
    Below (some (.inr e)) b y.2.1 ∧ ∀ m, y.1 = .sent m → b.1.2.runs.length < y.2.1.1.2.runs.length := by
  rw [show vaultAt k X ch (.fastSign l e ts m) b f = runC ch (lowAt k X ch) (l.pads false >>= fun x => bare (.fastSign e ts m x)) b f from rfl,
    Msg.runC_bind]
  have u := Lows.pads (k := k) (X := X) (ch := ch) (a := some (.inr e)) l b f
  generalize runC ch (lowAt k X ch) (l.pads false) b f = p at u ⊢
  have h := (core_brief e ts m p.1 p.2.1.1).runC ch (fun q (_ : Unit) f => (X.ora q, (), f)) () p.2.2
  exact ⟨u.trans ⟨h.1, .refl _, rfl⟩, fun _ v => u.1.2.1.trans_lt (h.2 _ v)⟩
theorem vault_run (n y) (b : Under G) (f : Feed) : let r := vaultAt k X ch (.sec (.run n y)) b f
    r.1 < r.2.1.2.1.names.length := by
  show b.2.1.names.length < (b.2.1.names ++ [_]).length
  simp
theorem vault_stop_state (l : Link G) (b : Under G) (f : Feed) : let y := vaultAt k X ch (.abort l) b f
    Below (some l.runBelow) b y.2.1 ∧ y.2.1.1.2 = b.1.2 ∧ y.2.1.1.1.tables = b.1.1.tables ∧ y.2.1.1.1.committed = b.1.1.committed ∧
      y.2.1.2 = b.2 ∧ y.2.2 = f := by
  rw [vaultAt_low]
  rcases hat : l.runBelow with e | e
  · simp only [Vault.answer, hat]
    rw [Msg.runC_bind, show runC ch (lowAt k X ch) (bare (.move (.abort e))) b f =
      (let w := coreAt X ch (.move (.abort e)) b.1 f; (w.1, (w.2.1, b.2), w.2.2)) from rfl, coreAt_stop]
    rcases b.1.1.runs[e]? with _ | r
    · exact ⟨.refl .., rfl, rfl, rfl, rfl, rfl⟩
    · have u (x) : Core (some (.inl e)) b.1 ({ b.1.1 with runs := b.1.1.runs.set e x }, b.1.2) :=
        ⟨(Holds.set ..).weaken fun _ x => x ▸ rfl, .refl ..⟩
      simp only [Option.elim]
      split_ifs
      · simp only [Link.discloseSeeds, Link.discloseKeys]
        rw [seq_eq_bind_map, Msg.runC_bind, map_eq_pure_bind, Msg.runC_bind, runC_shows]
        simp only []
        rw [map_eq_pure_bind, Msg.runC_bind, runC_shows]
        exact ⟨⟨u _, .refl _, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨⟨u _, .refl _, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Vault.answer, hat]
    exact ⟨.refl .., rfl, rfl, rfl, rfl, rfl⟩
end Refine.Helped.Frame
