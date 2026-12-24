#!/usr/bin/env python3
"""Writes the lists of calls under the claim ct (Spec/Claims/Calls) and their proofs (Proof/Impl/Claims/Calls.lean) from the theorems in Proof/Leak/
and from claim_says.list."""
import pathlib, re
L = pathlib.Path(__file__).resolve().parents[2] / "lean/Sylvanite"
# Left out: the same calls over other hash layers, finer shapes of results, contracts of the host, and the folders (steps of proofs).
OUT = "AnyHash AnyPerm SpongeSims PasswordsHost".split()
FILES = [p.stem for p in sorted(L.glob("Proof/Leak/*.lean")) if p.stem not in OUT and "\nsim_theorem" in p.read_text()]
SAYS = {tuple(k.split()): v for l in pathlib.Path(__file__).with_name("claim_says.list").read_text().splitlines() if l[0] != "#" for k, *v in [l.split(" : ")]}
(L / "Spec/Claims/Calls").mkdir(parents=True, exist_ok=True)
for p in (L / "Spec/Claims/Calls").glob("*.lean"):
    if p.stem not in FILES: p.unlink()


def terms(s):
    """The arguments of an application: names and bracketed terms."""
    out, depth = [""], 0
    for ch in s.strip():
        depth += (ch == "(") - (ch == ")")
        if ch.isspace() and not depth:
            out += [""] * bool(out[-1])
        else:
            out[-1] += ch
    return out


lists, proofs = [], ""
for f in FILES:
    out, calls, space = [], [], None
    for c in re.split(r"\n(?=\S)", (L / f"Proof/Leak/{f}.lean").read_bytes().decode()):
        if re.match(r"open .*(?<! in)$", c.strip()) and "\n" not in c.strip():
            out.append(c.strip())
        elif c.startswith("namespace "):
            space = c.split()[1]; out.append(c.strip())
        elif re.match(r"sim_theorem \S+_arm ", c):
            pass  # a call written out; the theorem after it states it
        elif m := re.match(r"(?:sim_)?theorem (\S+) : (?:∀ (.*?), )?Simulates(To)? (.*?)(?:(?<=\)) :=\s.*_arm\s*)?$", c, re.S):
            name, binders, to, rest = m.groups()
            args = terms(rest)
            x = " " + args.pop(0) if args[0].startswith("(X :=") else ""
            if not to: args.insert(1, "(fun _ => ())")
            assert len(args) == 5, (f, name)
            args.insert(0, args.pop(2))
            bs = re.findall(r"\((\w+) : (\w+)\)", binders or "")
            vs = ", ".join(v for v, _ in bs)
            pat = f"(i : {' × '.join(t for _, t in bs)})" if len(bs) > 1 else f"({vs} : {bs[0][1]})" if bs else "(_ : PUnit)"
            lets = "".join(f"let {v} := i{'.2' * k}{'.1' * (k + 1 < len(bs))}; " for k, (v, _) in enumerate(bs)) if len(bs) > 1 else ""
            body = "\n    ".join(" ".join(a.split()) for a in args)
            proof = f"{space}.{name}" + "".join(" " + v for v, _ in bs)
            # What api.rs declassifies is stated in Spec/Traced/Marks. Every other call needs a line in the list.
            xs = re.match(r"\(fun (.*?) =>", args[0])[1]
            words, said = (None, None) if f == "ConstantTime" else SAYS.pop((f, name))
            body += f"\n    (some fun {xs} => {words})" if words else "\n    none"
            said = f"told fun {xs} _ returns => by dsimp only; exact Leak.Said.{said}" if words else "nofun"
            calls.append((f"  -- {name}\n  ⟨fun {pat} => {lets}Claim.Call.mk{x}\n    {body}⟩",
                          f"fun {'(' + vs + ')' if bs else '_'} => ⟨" + (proof if to else f"of_trace ({proof})") + f", {said}⟩"))
        elif c.startswith("sim_theorem"):
            raise SystemExit(f"{f}: cannot read {c[:60]}")
        elif space and c.startswith(f"end {space}") and not calls:
            del out[max(i for i, x in enumerate(out) if x.startswith("namespace ")):]; space = None
        elif space and c.startswith(f"end {space}"):
            n = "calls" + re.sub(r"^(ConstantTime|Passwords|Tokens|Bridge|Shake)", "", f)
            out += [f"\nnoncomputable def {n} : List Claim.Calls := [", ",\n".join(a for a, _ in calls) + "]\n", c.strip()]
            full = f"{space}.{n}".removeprefix("Sylvanite."); lists.append(full)
            term = "⟨" + ",\n    ".join(b for _, b in calls) + "⟩" if len(calls) > 1 else f"({calls[0][1]})"
            proofs += f"\ntheorem {full.replace('.', '_')} : ∀ c ∈ {full}, c.ConstantTime :=\n  List.forall_iff_forall_mem.1 (show List.Forall _ [{', '.join('_' * len(calls))}] from\n    {term})\n"
            calls, space = [], None
    imports = "".join(re.findall(r"^import .*\n", (L / f"Spec/Claims/Calls/{f}.lean").read_text(), re.M))  # a new file needs these by hand
    head = imports + f"/-! The calls of Proof/Leak/{f}.lean under the claim ct. Written by tools/gen/claim_calls.py. -/\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    (L / f"Spec/Claims/Calls/{f}.lean").write_text(head + "\n".join(out) + "\n")
assert not SAYS, SAYS
(L / "Spec/Claims/Calls.lean").write_text("".join(f"import Sylvanite.Spec.Claims.Calls.{f}\n" for f in FILES) +
    "/-! Written by tools/gen/claim_calls.py. -/\nnamespace Sylvanite.Claim\n\n/-- The calls on secrets for which constant time is claimed. -/\n"
    "noncomputable def secretCalls : List Calls := List.flatten [\n  " + ",\n  ".join(lists) + "]\n\nend Sylvanite.Claim\n")
(L / "Proof/Impl/Claims").mkdir(exist_ok=True)
(L / "Proof/Impl/Claims/Calls.lean").write_text("import Sylvanite.Spec.Claims.Calls\n" + "".join(f"import Sylvanite.Proof.Leak.{f}\n" for f in FILES + [f"Said.{x}" for x in "Bridge Passwords Tokens".split()]) +
    """/-! Written by tools/gen/claim_calls.py. -/
namespace Sylvanite.Claim
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem of_trace {X V α : Type} {v : X → V} {f t} {s : X → Leak.Sim α} (h : Leak.Simulates v f t s) :
    Leak.SimulatesTo v (fun _ => ()) f t s := fun x y a e r => (h x y a e r).imp fun _ k => ⟨k, rfl⟩
theorem told {X α : Type} {f : X → Aeneas.Std.Result α} {t : X → Leak.Trace} {w : X → Leak.Tape} (h : ∀ x a, f x = .ok a → Leak.pubs (t x) = w x) :
    ∀ v ∈ some w, ∀ x a, f x = .ok a → Leak.pubs (t x) = v x := fun _ e => Option.some.inj e ▸ h
""" + proofs + "\ntheorem secretCalls_ct : ∀ c ∈ secretCalls, c.ConstantTime :=\n  List.forall_mem_flatten.2 (List.forall_iff_forall_mem.1 (show List.Forall _ [" +
    ", ".join("_" * len(lists)) + "] from\n    ⟨" + ", ".join(l.replace(".", "_") for l in lists) + "⟩))\n\nend Sylvanite.Claim\n")
