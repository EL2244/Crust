import MoulinUnaided.Proof.Whole.Committees.MarkRingServe
import MoulinUnaided.Proof.Whole.Committees.ToldMarkRingLines
import MoulinUnaided.Proof.Whole.Committees.ToldNet
open Common.Coin Common.Hop Moulin.Engine MoulinUnaided.Whole.DigestLayer.Lines.Ends.Ring MoulinUnaided.Whole.DigestLayer.Seeded MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed.Ring
open Classical
open MoulinUnaided.Whole.Pairwise (Prf)
open MoulinUnaided.Whole.Pairwise.OnHosts (Hosts Public Drawn Ora Above Vault sides inner atopHost)
open MoulinUnaided.Whole.DigestLayer.Lines (Many on Cross widen chain_on lost_on)
open MoulinUnaided.Whole.Pairwise.OnHosts.Ring (Grew can_inside vault_did layer_keeps)
open MoulinUnaided.Whole.DigestLayer.Lines.Ring (join heard_lines)
open MoulinUnaided.Whole.DigestLayer.Lines.Ends.Ring (read)
open MoulinUnaided.Whole.Pairwise.Ring (can_run can_law leaves_via)
open _root_.Common (Nothing)
open MoulinUnaided.Whole.BaseView (Can)
variable {G : Setup} {It Pad Share Long σ₀ Q α β : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {N : OnHosts.Hosts G}
  {A : Public N → Codes G It Pad Share Long} {Y : Seeded.Says G It} {nb : ℕ} {route : ℕ → ℕ → Option (Fin (n + 1))} {keep : Bool} {Λ : Many n R α}
  {S : ∀ x, Lines.Reach B (Λ.σ x)} {view : ∀ x, Λ.σ x → View G It} {Tie : ∀ x, List (Moulin.Engine.Task G) → Λ.σ x → Prop} {Good : ∀ x, Λ.σ x → Prop}
  {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {f : Public N → Prf G (chained G It Pad Share Long)} {level : ℕ}
  {ora : OnHosts.Drawn N → (y : OnHosts.Ora N _) → OnHosts.Above (game B A Y nb route Λ keep) (chained G It Pad Share Long) Nothing y.Reply}
variable (hG : G.Ok) (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
  (hT : ∀ x, Ring.Ties (Λ := Λ.at x) (on B (S x)) (view x) (Tie x))
include hB
theorem as_lines {p q s T} (y) : ∀ r ∈ ((starting B A Y nb route Λ keep p).law y ((q, s), T)).support, r.2.1.1 = q ∧ r.2.1.2.lines = s.lines ∨
    ∃ rt y', ∃ r' ∈ ((Side.starting B A Y nb rt Λ p).law y' ((q, s.lines), T)).support, r'.2.1 = (r.2.1.1, r.2.1.2.lines) := by
  intro r hr
  rcases law_cases (A := A) (Y := Y) (nb := nb) (route := route) (keep := keep) (p := p) hB y q s T with e | ⟨x, c, off, -, e⟩
  · obtain ⟨_, -, e⟩ := e r hr
    rw [e]; exact .inl ⟨rfl, rfl⟩
  obtain ⟨r', hr', e'⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ (PMF.mem_support_map_iff Prod.snd _ _).2 ⟨r, hr, rfl⟩)
  exact .inr ⟨_, _, r', hr', by rw [← e']; rfl⟩
theorem grows {p q s T} (y) (r) (hr : r ∈ ((starting B A Y nb route Λ keep p).law y ((q, s), T)).support) :
    r.2.1.1 = q ∧ ∀ x, (s.lines x).1.1.Le (r.2.1.2.lines x).1.1 := by
  obtain ⟨e, e'⟩ | ⟨_, _, r', h, e⟩ := as_lines hB y r hr
  · exact ⟨e, fun _ => e' ▸ .refl _⟩
  · have := Side.grows_lines hB _ r' h
    rwa [e] at this
include hG hT
theorem inner_step (k : OnHosts.Drawn N) (y : OnHosts.Low (net B A Y Λ) N) (t r)
    (h : Can (OnHosts.sides (game B A Y nb route Λ keep)) (raise (OnHosts.inner f (game B A Y nb route Λ keep) (sight B A Y Λ S) level ora k y t)) r) :
    (eye A Y nb route S view Tie).step y (Lines.Ends.Ring.read t) r.1 (Lines.Ends.Ring.read r.2) := by
  obtain ⟨m, ⟨q, s⟩, v⟩ := t
  have same : Grew v v := ⟨.refl v, id⟩
  have below {x} {t : Seeded.Book G It × Λ.σ x} (e : t.1 = (s.lines x).1)
      (ht : Tie x (Ring.tasks (s.lines x).1.1) (s.lines x).2 → Tie x (Ring.tasks (s.lines x).1.1) t.2) :
      let E := eye A Y nb route S view Tie; let z := (m, q, { s with lines := Function.update s.lines x t })
      (E.lost (m, q, s) → E.lost z) ∧ Grew v v ∧ (E.Good (m, q, s) → E.Good z) ∧ E.see z = E.see (m, q, s) :=
    ⟨lost_mono fun x' => Side.books_update e x' ▸ .refl _, same, fun hg => ⟨⟨hg.1.1, thin_update t ▸ hg.1.2.below (t := (t.1.1, t.2)) (congrArg Prod.fst e :) (ht (hg.1.2.good x).2.2.2)⟩,
      fun x' => (Side.books_update e x').symm ▸ hg.2 x'⟩,
      congrArg join (funext fun x' => by simp only [thin, Side.books_update e])⟩
  cases y with
  | aim y =>
    obtain ⟨x, y⟩ := y
    obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    obtain ⟨T, T', ho⟩ := can_run (Λ := starting B A Y nb route Λ keep q) (can_inside ho)
    rcases y with _ | y
    · rw [show (net B A Y Λ).aim (x, none) m = pure none from rfl, run_pure] at ho
      obtain ⟨a, z⟩ := o
      cases (PMF.mem_support_pure_iff _ _).1 ho
      exact ⟨id, same, rfl, rfl, fun _ => nofun⟩
    rw [show (net B A Y Λ).aim (x, some y) m = (fun z : Seeded.Book G It × View G It => (aim (A m) B Y z.1 z.2 y).map (Lines.spread x)) <$>
      call (Call.book x) from rfl, run_map, run_call, law_book hB, PMF.pure_map] at ho
    obtain ⟨a, z⟩ := o
    cases (PMF.mem_support_pure_iff _ _).1 ho
    refine ⟨id, same, rfl, rfl, fun hg a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain rfl : m = q := hg.1.1
    dsimp only [Lines.Ends.Ring.read] at hb
    split_ifs at hb
    · have e : (Lines.spread x b).step = .start := aim_empty (a := b) hb
      exact ⟨fun h => (h e).elim, fun _ _ h => by rw [e] at h; cases h⟩
    · exact aimed_lines hG hg.1.2 hb
  | go y off =>
    obtain ⟨x, y⟩ := y
    obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    obtain ⟨T, T', ho⟩ := can_run (Λ := starting B A Y nb route Λ keep q) (can_inside ho)
    rcases y with _ | y
    · erw [show (net B A Y Λ).go (x, none) off m = (fun s => ((s, Done.nothing), m)) <$> call (Call.drop x) from rfl, run_map, run_call,
        law_drop, PMF.pure_map] at ho
      obtain ⟨a, z⟩ := o
      cases (PMF.mem_support_pure_iff _ _).1 ho
      exact ⟨id, same, fun hg => .inr ⟨hg, .still nofun nofun fun _ _ _ _ _ => nofun⟩⟩
    erw [show (net B A Y Λ).go (x, some y) off m = (·, m) <$> call (Call.pass x y off) from rfl, run_map, run_call] at ho
    obtain ⟨⟨r, ⟨q', s'⟩, _⟩, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    obtain ⟨rfl, rfl⟩ : o = ((r, m), q', s') ∧ _ = T' :=
      ⟨Prod.ext (congrArg (·.1) e).symm (congrArg (·.2.1) e).symm, congrArg (·.2.2) e⟩
    obtain ⟨rfl, le⟩ : q' = q ∧ _ := grows hB _ _ hr
    refine ⟨lost_mono le, same, fun hg => ?_⟩
    obtain rfl : m = q' := hg.1.1
    by_cases ha : Admits B A route Λ m s x y
    · rw [law_pass_yes ha] at hr
      obtain ⟨r₁, hr₁, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have hb := hg.2.step hB r₁ hr₁
      rw [Side.law_pass_lines hB, if_pos ha.lines] at hr₁
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr₁
      cases e
      refine (pass_lines hG (hT x) hg.1.2 ha.lines hr').imp_right fun h => ⟨⟨⟨rfl, sure_births h.1 hb⟩, hb⟩, ?_⟩
      simp only [eye, Option.bind_some, if_neg ha.1]
      exact h.2
    · rw [law_pass_no ha] at hr
      cases (PMF.mem_support_pure_iff _ _).1 hr
      exact .inr ⟨hg, .still nofun nofun fun _ _ _ _ _ => nofun⟩
  | ora x =>
    obtain ⟨⟨a, q', s'⟩, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    obtain ⟨T, T', ho⟩ := can_law (Λ := starting B A Y nb route Λ keep q) (can_inside ho)
    obtain ⟨rfl, le⟩ : q' = q ∧ _ := grows hB _ _ ho
    refine ⟨lost_mono le, same, fun hx => ?_⟩
    cases x <;> try cases hx
    exact congrArg (m, ·) (law_free hB _ _ ho)
  | logged i e d x =>
    cases h.pure
    refine ⟨id, same, rfl, fun hb hg hn c j t hc => ?_⟩
    obtain ⟨x', y, hy, rfl, rfl, rfl, -⟩ := of_decide_eq_true hb
    exact heard_lines hG hg.1.2 hy hn hc
  | sealed => cases h.pure; exact ⟨id, same, rfl⟩
  | refit y t e π r' =>
    obtain ⟨x, _ | y⟩ := y <;> cases h.pure
    · exact ⟨id, same, id, rfl⟩
    refine below (Side.refit_book ..) fun ht => ?_
    simp only [Seeded.sight]
    split
    exacts [(hT _).regate _ _ _ _ ht, (hT _).repad _ _ _ _ _ _ ht, ht]
  | svc y =>
    obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    have := ho.leaves (leaves_via ((vault_did (B := net B A Y Λ) (f k.pk) level _ y v).leaves _) _)
    exact ⟨id, this.1, rfl, this.2⟩
theorem host_safe {K nb'} (x s r) (hs : (eye A Y nb route S view Tie).Safe s.2.1 (Lines.Ends.Ring.read s.2.2))
    (h : Can (OnHosts.sides (game B A Y nb route Λ keep)) (raise (OnHosts.atopHost K nb' f (game B A Y nb route Λ keep) (sight B A Y Λ S) level ora x s)) r) :
    (eye A Y nb route S view Tie).Safe r.2.2.1 (Lines.Ends.Ring.read r.2.2.2) := by
  obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
  rw [raise_serve] at ho
  exact Ring.Ends.can (r := o) Lines.Ends.Ring.read (inner_step hG hB hT s.1) (layer_keeps nb' x hs) ho
end MoulinUnaided.Whole.DigestLayer.Handed.Ring
