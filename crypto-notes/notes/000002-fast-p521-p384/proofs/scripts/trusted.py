#!/usr/bin/env python3
"""Writes TRUSTED.txt: the lines of the trusted models, parsers and macros, by the parts of the trusted base in ../SOUNDNESS.md.
Whole files are counted. A name that ends in ? is a file of which only some definitions are trusted; these have a total of their own."""
import glob, os, re, sys
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PARTS = """
T3 terms of the comparison with the standards of note 000014: Protocol/Standards/Link
T4 model of x86-64: Isa/{Word,Micro,Instr,Observer,Sem,Run} Isa/X86/{Syntax,Scalar,Vector}
T4 model of AArch64, beyond the words, states and steps it shares: Isa/A64/{Syntax,Sem}
T5 parser of x86-64 assembly: Isa/{Lex,Text,Include,Names} Isa/X86/Parse
T5 parser of AArch64 assembly, beyond Text and Include: Isa/A64/Parse
T5 macros: Machine/include/*.*
T7 parser of C: Edge/{Cpp,ReadC,Known,Switches,Texts,Include} Edge/include/*.*
T7 parser of LLVM IR: Small/Check/Llvm
T7 reader of dumps and tables as words: Small/Reading/Words Small/Check/Reading
T7 code that writes out parsed programs: Kernel/Written Isa/Kernel/Quote
T12 Go, the standards: Spec/{Params,Curve,Short,P384,P521} Protocol/{Der,Ecdsa,EcdsaExec,Ecdh,Rfc6979,SignExec,Sha2,Bytes,Encoding,EncodingExec}
    GoSmall/Math/{Comb?,Ecdsa?}
T12 Go, top layer: GoSmall/Check/{Tree,Ssa,SsaMemory,SsaRun,Vectors,VectorPlanes,VectorPairs,VectorTrios,WordUnits} GoSmall/Check/Trace{Acts,Fields,Secret,Expect?} Isa/Sym/Trie
    GoSmall/Trace/{Meaning,Ideal,Says,Run?,Signer?,Spine?,Started?,Unhooked?,Forms/*,drivers.go.txt,dump_test.go.txt,dump_amd64_test.go.txt,dump_arm64_test.go.txt,gen.py,printer/body.go,printer/dump.go,printer/pin.go.txt,printer/signals_linux.go.txt,printer/frame*.go.txt,printer/reader.go.txt,printer/standard.go.txt}
T12 Go, link between layers: GoSmall/Seam/{Bind,Memory,Serving,Spec,Targets,Ends,All?,Same?} GoSmall/Trace/Link/{Impl,Plan,Runs,Fine,Served,Witness?,Tie?,TieIfma?,TieAvx2?,TieNeon?,Timed?,Planes?,Pairs?,Trios?,Units?}
T12 Go, code on words: GoSmall/Check/ReadWords Edge/{Core,Wp,QuietDef,Sym/Rel}
    GoSmall/Words/{Spec,VectorSpec,Served,ModulusSpecs,go.txt,dump/main.go,dump.sh,BitsBase?,PlanesBase?,BitsShapes?,*Main?,[!K]*Read?,ElementsScans?,Entries*?,Woven?,Time?,UnitsTime?,*Code?,driver.go,calls_elements.go,planes_calls.go,vectors_amd64.go,vectors_arm64.go}
T12 Go, assembly, statements: GoSmall/Asm/{Spec,Units,Served,Serves,NeonCode,Divide30Spec,LagSpec,Divide?} GoSmall/Check/{Calls,DivideCalls,Divide30Calls,LagCalls,Dump}
T12 Go, assembly, scripts: GoSmall/Asm/{dump.py,regen.sh,check.sh,gate.py,pinned.txt}
T12 Go, assembly, models: Isa/{Word,Contract,Source} Isa/{Micro,Instr,Observer,Sem,Run,Lex,Text,Include,Names} Isa/X86/{Syntax,Scalar,Vector,Parse} Isa/A64/{Syntax,Sem,Parse}
T4 statements on the routines: Small/Routine/Stated Isa/{Abi,Layer} Isa/A64/{Abi,Layer} Cert/Shell/{P384,P521}/Defs? Cores/Common/Scaled? Routines/Doubles/{ChecksData?,MainData?}
T13 models for the translation of the crate: ../Fastp/FunsExternal
"""


def expand(s):
    m = re.search(r'{([^{}]*)}', s)
    return [y for x in m[1].split(',') for y in expand(s[:m.start()] + x + s[m.end():])] if m else [s]


sys.path.insert(0, 'tools-machine'); import modules
out = ['Lines of whole files under NistP/, and under Isa/ in note 000015. In brackets: files of which only some definitions are trusted.', '']
for part in re.sub(r'\n +', ' ', PARTS).strip().split('\n'):
    title, names = part.split(': ')
    rows = []
    for name in (y for x in names.split() for y in expand(x)):
        some = name.endswith('?')
        name = name.rstrip('?')
        top = '../../000015-processor-model/lean/' if name[:4] == 'Isa/' else 'NistP/'
        files = sorted(glob.glob(top + name + ('' if '.' in os.path.basename(name) else '.lean')))
        assert files and not any(map(modules.packed, files)), name
        rows += [(sum(1 for _ in open(f)), os.path.relpath(f, top), some) for f in files]
    whole, rest = (sum(n for n, _, s in rows if s == k) for k in (False, True))
    out += ['%6d  %s' % (whole, title) + (' [and %d]' % rest if rest else '')]
    out += ['%6d    %s' % (n, '[%s]' % f if s else f) for n, f, s in rows] + ['']
open('TRUSTED.txt', 'w').write('\n'.join(out))
