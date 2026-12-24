import Model.RO.Kem
namespace E2E.RO
open MM Classical Skel E2E

abbrev Ky := Fin 32 → Fin 256
variable (K : Kem)
/-- The state of kemSys, with the number of each key. -/
structure HSt where
  keys : Party → Option (K.EK × K.DK) := fun _ => none
  idx : Party → Nat := fun _ => 0
  nk : Nat := 0
  cnt : Party → Nat := fun _ => 0
  made : List (Party × K.CT × Ky) := []
variable {K}
def HSt.add (s : HSt K) (p : Party) (x : K.EK × K.DK) : HSt K :=
  { s with keys := upd s.keys p (some x), idx := upd s.idx p s.nk, nk := s.nk + 1 }
/-- The key of p, made now from src if p has none. -/
noncomputable def ensure (nk : Nat) (src : Nat → Dist (K.EK × K.DK)) (s : HSt K) (p : Party) : Dist (HSt K × K.EK × K.DK) :=
  match s.keys p with
  | some x => .pure (s, x)
  | none => if nk ≤ s.nk then .zero else (src s.nk).map fun x => (s.add p x, x)
/-- A ciphertext, the key that goes with it, and whether the pair is kept. -/
noncomputable def encM (ideal : Bool) (e : K.EK) : Dist (K.CT × Ky × Bool) :=
  (K.enc e).bind fun r => if ideal then (unifT Ky).map fun k => (r.1, k, true) else .pure (r.1, r.2, false)
def HSt.sent (s : HSt K) (p : Party) (r : K.CT × Ky × Bool) : HSt K :=
  { s with cnt := upd s.cnt p (s.cnt p + 1), made := if r.2.2 then (p, r.1, r.2.1) :: s.made else s.made }
noncomputable def HSt.find (s : HSt K) (p : Party) (ct : K.CT) : Option (Party × K.CT × Ky) :=
  s.made.find? fun e => e.1 = p ∧ e.2.1 = ct
/-- Ciphertext number c for key number v comes before ciphertext number t for key number u. -/
def earlier (u t v c : Nat) : Bool := v < u ∨ (v = u ∧ c < t)
/-- The law of ciphertext number c for key number v: the challenge ch at (u, t). -/
noncomputable def lawC (u t : Nat) (ch : K.CT × Ky × Bool) (v c : Nat) (e : K.EK) : Dist (K.CT × Ky × Bool) :=
  if v = u ∧ c = t then .pure ch else encM (earlier u t v c) e

noncomputable def ccaStep (nk cm u t : Nat) (ek : K.EK) (ct : K.CT) (k : Ky) (s : HSt K) :
    KemQ K → Prog K.CT Ky (KemA K × HSt K)
  | .ek p => .coin (ensure nk (fun _ => K.gen) s p) fun y => .ret (.ek (if y.1.idx p = u then ek else y.2.1), y.1)
  | .enc p => .coin (ensure nk (fun _ => K.gen) s p) fun y => if cm ≤ y.1.cnt p then Prog.fail else
      .coin (lawC u t (ct, k, true) (y.1.idx p) (y.1.cnt p) (if y.1.idx p = u then ek else y.2.1)) fun r =>
        .ret (.ct r.1 r.2.1, y.1.sent p r)
  | .dec p c => .coin (ensure nk (fun _ => K.gen) s p) fun y => match y.1.find p c with
      | some e => .ret (.key e.2.2, y.1)
      | none => if y.1.idx p = u then .ask c fun a => .ret (.key a, y.1) else .ret (.key (K.dec y.2.2 c), y.1)

/-- **The adversary**, for the challenge in ciphertext number t for key number u. -/
noncomputable def ccaOf (K : Kem) (nk cm : Nat) (T : Prog (KemQ K) (KemA K) Bool) (u t : Nat) (ek : K.EK) (ct : K.CT) (k : Ky) :
    Prog K.CT Ky Bool := (T.via (ccaStep nk cm u t ek ct k) {}).map Prod.fst

end E2E.RO
