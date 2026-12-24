import Refine.MoulinSealed.Statement.Span
import Refine.MoulinSealed.Proof.Apart
import Refine.MoulinSealed.Proof.Model
/-! # A step has one value in the whole reading and in the local one -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof
section
variable {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {α β : Type} {P : Q → Prop} {ans ans' : (q : Q) → A q}
/-- Each call on the path that the answers take meets P. -/
def Within (P : Q → Prop) (ans : (q : Q) → A q) {α : Type} : Prog Q A α → Prop
  | .ret _ => True | .draw p k => Within P ans (k p.support_nonempty.some) | .ask q k => P q ∧ Within P ans (k (ans q))
theorem Within.value (h : ∀ q, P q → ans q = ans' q) {p : Prog Q A α} (w : Within P ans p) : value ans p = value ans' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ w
  | ask q k ih => exact (ih _ w.2).trans (by rw [h q w.1]; rfl)
theorem within_bind (p : Prog Q A α) (f : α → Prog Q A β) : Within P ans (p >>= f) ↔ Within P ans p ∧ Within P ans (f (value ans p)) := by
  induction p with
  | ret a => exact ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | draw q k ih => exact ih _
  | ask q k ih => exact (and_congr_right fun _ => ih _).trans and_assoc.symm
theorem within_pure (a : α) : Within P ans (pure a : Prog Q A α) := trivial
theorem within_map (f : α → β) {p : Prog Q A α} (h : Within P ans p) : Within P ans (f <$> p) := (within_bind p _).2 ⟨h, trivial⟩
theorem within_mapM {f : α → Prog Q A β} (h : ∀ a, Within P ans (f a)) : ∀ l : List α, Within P ans (l.mapM f)
  | [] => trivial
  | a :: l => by rw [List.mapM_cons, within_bind, within_bind]; exact ⟨h a, within_mapM h l, trivial⟩
theorem within_each : ∀ (n : ℕ) {f : Fin n → Prog Q A β}, (∀ c, Within P ans (f c)) → Within P ans (each n f)
  | 0, _, _ => trivial
  | n + 1, f, h => by rw [each, within_bind, within_bind]; exact ⟨h 0, within_each n fun c => h _, trivial⟩
theorem within_via {f : (x : Q') → Prog Q A (A' x)} (h : ∀ x, Within P ans (f x)) (p : Prog Q' A' α) : Within P ans (p.via f) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih _
  | ask q k ih => exact (within_bind _ _).2 ⟨h q, ih _⟩
end
variable {G : Setup} {V : Type} (W : Whole G) (i : Party G) (keys : Party G → Dig) (hedge : Dig) (s : Sealed.Source) (v : Dig) (y : Option Mark)
/-- The point names the source s, the hash v or the sum y, if it names one. -/
def ReadsOn : Point G → Prop | .draw _ s' => s' = s | .hash (.view v' ..) => v' = v | .hash (.part _ _ y') => y' = y | _ => True
def AsksAt : Want G → Prop | .nonce s' | .seeds s' _ => s' = s | .hash x => ReadsOn s v y (.hash x) | .pub x => ReadsOn s v y x | _ => True
theorem point_near {x : Point G} (h : ReadsOn s v y x) : (W.near x).point x = (W.on s v y).point x := by
  rcases x with (_ | _ | _ | _ | _) | ⟨k, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | (cases h; rfl) | rfl
theorem asks_near (x : Want G) (h : AsksAt s v y x) : W.asks i keys hedge x = (W.on s v y).asks i keys hedge x := by
  refine Within.value (P := Sum.elim (fun _ => True) (ReadsOn s v y)) (fun z hz => by cases z <;> [rfl; exact point_near W s v y hz]) ?_
  have one {x : Point G} (h : ReadsOn s v y x) : Within (Sum.elim (fun _ => True) (ReadsOn s v y)) W.oracle (at' x) := ⟨h, trivial⟩
  cases x <;> simp only [Want.real, within_bind]
  case ora => exact ⟨trivial, trivial⟩
  case hash | pub => exact one h
  case nonce => exact ⟨one h, one trivial⟩
  case seeds => exact ⟨one h, one trivial, one trivial⟩
  case runKey | tag => exact one trivial
  case check | expects => exact within_map _ (one trivial)
  case due => apply within_map; apply within_mapM; intro; exact one trivial
  case close =>
    refine ⟨by apply within_mapM; intro; exact one trivial, by apply within_mapM; intro; exact one trivial, ?_⟩
    split <;> simp only [within_bind] <;> [exact ⟨by apply within_mapM; intro; exact one trivial, one trivial, trivial⟩; exact ⟨trivial, one trivial, trivial⟩]
variable {s v y} {ans : (x : Want G) → x.Ans} (D : Sealed.Form G V) (l : Sessions.Shares G) (a : Proc G)
theorem within_want {x : Want G} (h : AsksAt s v y x := by trivial) : Within (AsksAt s v y) ans (want x) := ⟨h, trivial⟩
theorem within_inner (c old new k x) : Within (AsksAt s v y) ans (a.inner i D l c old new k x) := within_via (fun x => by
  rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ <;> first | exact within_want | exact (within_bind _ _).2 ⟨within_want, within_want⟩) _
theorem within_begin (nonces list) : Within (AsksAt a.source (ans (.hash (.rid a.t (Sealed.only a.t.parties nonces)))) none) ans (a.begin i D l nonces list) := by
  unfold Proc.begin
  refine (within_bind _ _).2 ⟨within_want rfl, ?_⟩
  split
  · trivial
  · simp only [within_bind]
    exact ⟨within_want, within_want rfl, within_inner .., within_want rfl, by apply within_mapM; intro; exact within_want,
      by apply within_mapM; intro; exact (within_bind _ _).2 ⟨within_want, within_want⟩, trivial⟩
theorem within_reply (r handed tags list) : Within (AsksAt a.source a.th y) ans (a.reply i D l r handed tags y list) := by
  have coins : Within (AsksAt a.source a.th y) ans (a.coins i r.sid) := by
    unfold Proc.coins
    split
    · refine (within_bind _ _).2 ⟨within_want rfl, within_map _ (within_each _ fun c => ?_)⟩
      first | exact within_want | exact within_map _ within_want
    · trivial
  unfold Proc.reply
  refine (within_bind _ _).2 ⟨within_want rfl, ?_⟩
  split
  · trivial
  split <;> refine (within_bind _ _).2 ⟨by first | trivial | (cases y <;> [trivial; exact within_want]), ?_⟩ <;> dsimp only <;> split <;> try trivial
  all_goals
    simp only [within_bind]
    refine ⟨within_want rfl, coins, within_inner .., ?_⟩
    split
    · simp only [within_bind]; exact ⟨within_want rfl, within_want, trivial⟩
    · trivial
    · split <;> trivial
theorem within_handed (marks) : Within (AsksAt s v y) ans (a.handed i marks) := (within_bind _ _).2 ⟨by apply within_mapM; intro; exact within_want, trivial⟩
theorem within_stop : Within (AsksAt a.source v y) ans (a.stop i) := by
  unfold Proc.stop
  split
  · trivial
  · simp only [within_bind]
    exact ⟨within_want rfl, by apply within_mapM; intro; exact within_want, within_want, trivial⟩
theorem span_claim : SpanClaim W i keys hedge D l := by
  have near {α : Type} {s v y} {p : Steps G α} (h : Within (AsksAt s v y) (W.asks i keys hedge) p) : W.runs i keys hedge p = (W.on s v y).runs i keys hedge p :=
    h.value (asks_near W i keys hedge s v y)
  refine ⟨fun s v y => asks_near W i keys hedge s v y _ rfl, fun a _ _ => near (within_begin ..), fun a _ _ _ _ _ => near (within_reply ..),
    fun a _ _ => ⟨fun _ => near (within_handed ..), near (within_stop ..)⟩, fun a armed x => ?_⟩
  cases x <;> refine near ?_ <;> unfold Proc.take <;> split <;> try trivial
  all_goals dsimp only
  case online k x tags _ =>
    unfold Proc.online
    split <;> [split; trivial] <;> [skip; trivial]
    simp only [within_bind]; exact ⟨within_want, within_inner .., trivial⟩
  all_goals split <;> [skip; trivial]
  exacts [within_begin .., within_reply .., within_handed .., within_stop .., by
    unfold Proc.sign; split <;> [(simp only [within_bind]; exact ⟨within_want, within_inner .., trivial⟩); trivial]]
set_option maxHeartbeats 1000000 in
theorem span_apart : SpanApart W := by
  intro S hd hp hl x z sx sz ne e
  have enc {p q : List Bytes} (e : encode p = encode q) (hp : Code.ShortParts p) (hq : Code.ShortParts q) : p = q := Code.encode_inj hp hq e
  have via (s y) (e1 : (W.near x).input x = Reading.input { W.on s 0 y with listed := S } x) (e2 : (W.near z).input z = Reading.input { W.on s 0 y with listed := S } z)
      (a : Small { W.on s 0 y with listed := S } x) (b : Small { W.on s 0 y with listed := S } z) : Alike { W.on s 0 y with listed := S } x z :=
    apart { W.on s 0 y with listed := S } ⟨hd.1, hp s, hd.2.2⟩ x z a b (fun c => ne (e1.trans c)) (e1.symm.trans (e.trans e2))
  rcases x with (_ | ⟨v, r, f⟩ | _ | _ | ⟨h, t, y⟩) | ⟨k, _ | _ | _⟩ | ⟨_, s⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact (ne rfl).elim
  · rcases z with (_ | ⟨v', r', f'⟩ | _ | _ | _) | ⟨k, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try (cases e; done)
    have rows (v) (f : Party G → Dig) : ((W.listed v).flatMap fun j => List.ofFn (f j)).length < 2 ^ 61 := by
      have := hl v; rw [List.length_flatMap]; simp; omega
    have lv : (label "view").length ≤ 64 := by decide +kernel
    have a : (W.common v r).length < 2 ^ 60 := sx; have b : (W.common v' r').length < 2 ^ 60 := sz
    have q := enc (Fun.hash.inj (Option.some.inj e)) (by simp only [Code.short_cons, List.length_ofFn]; exact ⟨by omega, by omega, a.trans (by norm_num), rows _ _, Code.short_nil⟩)
      (by simp only [Code.short_cons, List.length_ofFn]; exact ⟨by omega, by omega, b.trans (by norm_num), rows _ _, Code.short_nil⟩)
    simp only [List.cons.injEq, List.ofFn_inj] at q
    obtain ⟨-, rfl, q₁, q₂, -⟩ := q
    exact ⟨rfl, q₁, rows_inj q₂⟩
  · rcases z with (_ | _ | _ | _ | ⟨h', t', y'⟩) | ⟨k, _ | _ | _⟩ | ⟨_, s'⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      (try first | exact via 0 y rfl rfl sx sz | exact via s' y rfl rfl sx sz | (cases e; done))
    have z (o : Option Mark) : (o.elim [] List.ofFn).length = if o.isSome then 48 else 0 := by cases o <;> simp
    have a : (W.own y h t).length < 2 ^ 60 := sx; have b : (W.own y' h' t').length < 2 ^ 60 := sz
    have q := enc (p := [W.own y h t ++ y.elim [] List.ofFn]) (q := [W.own y' h' t' ++ y'.elim [] List.ofFn]) (Fun.g.inj (Option.some.inj e)).2
      (by simp only [Code.short_cons, List.length_append, z]; exact ⟨by split <;> omega, Code.short_nil⟩)
      (by simp only [Code.short_cons, List.length_append, z]; exact ⟨by split <;> omega, Code.short_nil⟩)
    intro same
    obtain ⟨q₁, q₂⟩ := List.append_inj' (List.cons.inj q).1 (by rw [z, z, same])
    obtain rfl : y = y' := by rcases y with _ | y <;> rcases y' with _ | y' <;> first | rfl | exact congrArg some (List.ofFn_injective q₂) | cases same
    exact ⟨q₁, rfl⟩
  on_goal 2 =>
    rcases z with (_ | _ | _ | _ | ⟨h', t', y'⟩) | ⟨k, _ | _ | _⟩ | ⟨_, s'⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      (try first | exact via s none rfl rfl sx sz | exact via s y' rfl rfl sx sz | (cases e; done))
    obtain ⟨a, -, b⟩ := Fun.prf.inj (Option.some.inj e)
    have q := Code.encode_inj_of_lengths (by simp [Whole.on, Whole.near, hp, MoulinMajority.le]) b
    simp only [List.cons.injEq, List.ofFn_inj] at q a
    rw [a, Prod.ext (le_inj (k := 8) sx sz q.2.1) q.2.2.1]; rfl
  all_goals
    rcases z with (_ | _ | _ | _ | ⟨h', t', y'⟩) | ⟨k, _ | _ | _⟩ | ⟨_, s'⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | exact via 0 none rfl rfl sx sz | exact via s' none rfl rfl sx sz | exact via 0 y' rfl rfl sx sz | cases e
end Refine.MoulinSealed
